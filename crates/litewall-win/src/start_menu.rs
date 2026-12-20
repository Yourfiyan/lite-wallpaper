//! Windows 11 Start Menu + Search flyout Customizer via in-process XAML Diagnostics TAP
//! (`LiteWallpaper.TaskbarTap.dll` started with `"start|<map>|<event>|<target>"`).
//! The `start` prefix is shared by both hosts: `StartMenuExperienceHost.exe` and the
//! `SearchHost.exe` flyout that takes over when the user begins typing. The trailing
//! `<target>` field tells the TAP which visual tree it was attached to.
//! Gracefully reports unsupported on Windows 10 (`< 22000`) with zero errors.

use crate::session::windows_build;
use crate::strings::to_wide;
use crate::taskbar::{
    invoke_initialize_xaml_diagnostics, is_policy_block_hr, is_transient_xaml_attach_result,
    resolve_tap_dll_path, TapStatus,
};
use litewall_core::start_menu::{start_menu_size_code, start_menu_style_code, StartMenuSettings};
use litewall_core::Json;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use windows::core::{BOOL, HRESULT, PCWSTR};
use windows::Win32::Foundation::{CloseHandle, HANDLE, HWND, INVALID_HANDLE_VALUE, LPARAM};
use windows::Win32::Security::Authorization::ConvertStringSecurityDescriptorToSecurityDescriptorW;
use windows::Win32::Security::{PSECURITY_DESCRIPTOR, SECURITY_ATTRIBUTES};
use windows::Win32::System::Diagnostics::ToolHelp::{
    CreateToolhelp32Snapshot, Process32FirstW, Process32NextW, PROCESSENTRY32W, TH32CS_SNAPPROCESS,
};
use windows::Win32::System::Memory::{
    CreateFileMappingW, MapViewOfFile, OpenFileMappingW, UnmapViewOfFile, FILE_MAP_ALL_ACCESS,
    MEMORY_MAPPED_VIEW_ADDRESS, PAGE_READWRITE,
};
use windows::Win32::System::RemoteDesktop::ProcessIdToSessionId;
use windows::Win32::System::Threading::{
    CreateEventW, GetCurrentProcessId, OpenEventW, SetEvent, EVENT_MODIFY_STATE,
    SYNCHRONIZATION_SYNCHRONIZE,
};
use windows::Win32::UI::WindowsAndMessaging::{
    EnumWindows, FindWindowW, GetClassNameW, GetWindowThreadProcessId,
};

const START_TAP_SHARED_MAGIC: u32 = 0x4C57_534D; // 'LWSM'
const START_TAP_SHARED_VERSION: u32 = 15;

/// Appended to the TAP init data so the in-process worker knows which host tree
/// it is attached to. Older runtimes sent only `"start|<map>|<event>"`; the TAP
/// treats a missing field as `menu` so that handshake keeps working.
pub const START_TAP_TARGET_MENU: &str = "menu";
pub const START_TAP_TARGET_SEARCH: &str = "search";

#[repr(C)]
struct StartTapSharedState {
    magic: u32,
    version: AtomicU32,
    seq: AtomicU32,
    enabled: AtomicU32,
    style: AtomicU32,
    opacity: AtomicU32,
    corner_radius: AtomicU32,
    size: AtomicU32,
    hide_recommended: AtomicU32,
    hide_all_apps: AtomicU32,
    hide_search: AtomicU32,
    hide_footer: AtomicU32,
    shutdown: AtomicU32,
    tap_attached: AtomicU32,
    styled_surfaces: AtomicU32,
    applied_seq: AtomicU32,
    last_hr: AtomicI32,
    runtime_pid: AtomicU32,
    vtc_calls: AtomicU32,
    vtc_apply_ok: AtomicU32,
    diag_advise_hr: AtomicI32,
    // Search-host diagnostics (first slots of the former `_reserved`; layout
    // and version are unchanged, older peers just see zeros).
    search_blur_targets: AtomicU32,
    search_blur_applied: AtomicU32,
    search_reapply_count: AtomicU32,
    search_blur_failures: AtomicU32,
    _reserved: [u32; 7],
}
const _: () = assert!(std::mem::size_of::<StartTapSharedState>() == 128);

#[derive(Clone, PartialEq, Eq)]
struct StartTapConfigParams {
    enabled: bool,
    style: u32,
    opacity: u32,
    corner_radius: u32,
    size: u32,
    hide_recommended: bool,
    hide_all_apps: bool,
    hide_search: bool,
    hide_footer: bool,
}

impl StartTapConfigParams {
    fn from_settings(s: &StartMenuSettings) -> Self {
        Self {
            enabled: s.enabled,
            style: start_menu_style_code(&s.style),
            opacity: u32::from(s.opacity.min(100)),
            corner_radius: u32::from(s.corner_radius.min(28)),
            size: start_menu_size_code(&s.size),
            hide_recommended: s.hide_recommended,
            hide_all_apps: s.hide_all_apps,
            hide_search: s.hide_search,
            hide_footer: s.hide_footer,
        }
    }
}

#[derive(Clone, Debug)]
struct StartTapTelemetry {
    status: TapStatus,
    styled_surfaces: u32,
    last_hr: i32,
    vtc_calls: u32,
    vtc_apply_ok: u32,
    diag_advise_hr: i32,
    blur_targets: u32,
    blur_applied: u32,
    reapply_count: u32,
    blur_failures: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StartHostKind {
    /// `StartMenuExperienceHost.exe` (Windows.UI.Core.CoreWindow titled "Start").
    Menu,
    /// `SearchHost.exe` (same CoreWindow class, titled "Search").
    Search,
}

impl StartHostKind {
    fn exe_name(self) -> &'static str {
        match self {
            Self::Menu => "StartMenuExperienceHost.exe",
            Self::Search => "SearchHost.exe",
        }
    }

    fn core_window_title(self) -> &'static str {
        match self {
            Self::Menu => "Start",
            Self::Search => "Search",
        }
    }

    fn tap_target(self) -> &'static str {
        match self {
            Self::Menu => START_TAP_TARGET_MENU,
            Self::Search => START_TAP_TARGET_SEARCH,
        }
    }

    /// SearchHost runs inside an AppContainer on recent Windows 11 builds, so
    /// its shared objects additionally grant ALL APPLICATION PACKAGES.
    fn app_container_host(self) -> bool {
        self == Self::Search
    }

    fn map_prefix(self) -> &'static str {
        match self {
            Self::Menu => "LiteWallStartTap",
            Self::Search => "LiteWallSearchTap",
        }
    }

    fn event_prefix(self) -> &'static str {
        match self {
            Self::Menu => "LiteWallStartTapEvt",
            Self::Search => "LiteWallSearchTapEvt",
        }
    }
}

/// Attach slot for one host process. Holds the shared-memory bridge, the
/// injection state machine, and retry bookkeeping for a single `SearchHost.exe`
/// or `StartMenuExperienceHost.exe` instance.
struct StartHostTapBridge {
    kind: StartHostKind,
    map_handle: HANDLE,
    view: MEMORY_MAPPED_VIEW_ADDRESS,
    config_event: HANDLE,
    map_name: String,
    event_name: String,
    host_pid: u32,
    init_result: Arc<Mutex<Option<(HRESULT, Instant)>>>,
    init_in_flight: bool,
    init_active: Arc<AtomicBool>,
    dll_missing: bool,
    retry_count: u32,
    next_retry_at: Option<Instant>,
    last_snapshot_at: Option<Instant>,
    seq: u32,
    last_pushed: Option<StartTapConfigParams>,
}

impl StartHostTapBridge {
    fn new(kind: StartHostKind) -> Self {
        Self {
            kind,
            map_handle: HANDLE::default(),
            view: MEMORY_MAPPED_VIEW_ADDRESS::default(),
            config_event: HANDLE::default(),
            map_name: String::new(),
            event_name: String::new(),
            host_pid: 0,
            init_result: Arc::new(Mutex::new(None)),
            init_in_flight: false,
            init_active: Arc::new(AtomicBool::new(false)),
            dll_missing: false,
            retry_count: 0,
            next_retry_at: None,
            last_snapshot_at: None,
            seq: 1,
            last_pushed: None,
        }
    }

    fn reset_retries(&mut self) {
        self.retry_count = 0;
        self.next_retry_at = None;
        if !self.init_active.load(Ordering::Acquire) {
            self.init_in_flight = false;
            *self.init_result.lock().unwrap() = None;
        }
    }

    /// Drops all state tied to a host process that has exited or been replaced.
    /// Called when SearchHost restarts so the next instance gets a fresh
    /// mapping, a fresh injection and a clean retry budget.
    fn detach_host(&mut self) {
        self.cleanup_ipc();
        self.host_pid = 0;
        self.retry_count = 0;
        self.next_retry_at = None;
        self.last_snapshot_at = None;
        if !self.init_active.load(Ordering::Acquire) {
            self.init_in_flight = false;
            *self.init_result.lock().unwrap() = None;
        }
    }

    fn current_host_pid(&mut self) -> u32 {
        let cls = to_wide("Windows.UI.Core.CoreWindow");
        let title = to_wide(self.kind.core_window_title());
        let hwnd = unsafe { FindWindowW(PCWSTR(cls.as_ptr()), PCWSTR(title.as_ptr())) }
            .unwrap_or_default();
        if !hwnd.0.is_null() {
            let mut pid = 0u32;
            unsafe {
                GetWindowThreadProcessId(hwnd, Some(&mut pid));
            }
            if pid != 0 {
                return pid;
            }
        }
        if self
            .last_snapshot_at
            .is_some_and(|t| t.elapsed() < Duration::from_secs(2))
        {
            return self.host_pid;
        }
        self.last_snapshot_at = Some(Instant::now());
        unsafe {
            let mut own_session = 0u32;
            let _ = ProcessIdToSessionId(GetCurrentProcessId(), &mut own_session);
            let Ok(snap) = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0) else {
                return 0;
            };
            let mut entry = PROCESSENTRY32W {
                dwSize: std::mem::size_of::<PROCESSENTRY32W>() as u32,
                ..Default::default()
            };
            let mut found = 0u32;
            if Process32FirstW(snap, &mut entry).is_ok() {
                loop {
                    let nul = entry
                        .szExeFile
                        .iter()
                        .position(|&c| c == 0)
                        .unwrap_or(entry.szExeFile.len());
                    let name = String::from_utf16_lossy(&entry.szExeFile[..nul]);
                    if name.eq_ignore_ascii_case(self.kind.exe_name()) {
                        let mut sess = u32::MAX;
                        if ProcessIdToSessionId(entry.th32ProcessID, &mut sess).is_ok()
                            && sess == own_session
                        {
                            found = entry.th32ProcessID;
                            break;
                        }
                    }
                    if Process32NextW(snap, &mut entry).is_err() {
                        break;
                    }
                }
            }
            let _ = CloseHandle(snap);
            found
        }
    }

    fn shared(&self) -> Option<&StartTapSharedState> {
        if self.view.Value.is_null() {
            None
        } else {
            let s = unsafe { &*(self.view.Value as *const StartTapSharedState) };
            if s.magic == START_TAP_SHARED_MAGIC
                && s.version.load(Ordering::Acquire) == START_TAP_SHARED_VERSION
            {
                Some(s)
            } else {
                None
            }
        }
    }

    fn ensure_mapping(&mut self, host_pid: u32) -> Option<(String, String, u32)> {
        let rt_pid = unsafe { GetCurrentProcessId() };
        if !self.view.Value.is_null()
            && !self.config_event.0.is_null()
            && !self.map_name.is_empty()
            && !self.event_name.is_empty()
            && self.host_pid == host_pid
        {
            return Some((self.map_name.clone(), self.event_name.clone(), rt_pid));
        }
        self.cleanup_ipc();
        let sddl_wide = crate::ipc::tap_object_sddl(self.kind.app_container_host()).ok();
        let mut sd = PSECURITY_DESCRIPTOR::default();
        let mut sa = SECURITY_ATTRIBUTES::default();
        let sa_ptr = if let Some(ref sddl) = sddl_wide {
            if unsafe {
                ConvertStringSecurityDescriptorToSecurityDescriptorW(
                    PCWSTR(sddl.as_ptr()),
                    1,
                    &mut sd,
                    None,
                )
            }
            .is_ok()
            {
                sa.nLength = std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32;
                sa.lpSecurityDescriptor = sd.0;
                Some(&sa as *const SECURITY_ATTRIBUTES)
            } else {
                None
            }
        } else {
            None
        };

        let map_name = format!(
            "Local\\{}-v{START_TAP_SHARED_VERSION}-{host_pid}",
            self.kind.map_prefix()
        );
        let event_name = format!(
            "Local\\{}-v{START_TAP_SHARED_VERSION}-{host_pid}",
            self.kind.event_prefix()
        );
        let map_w = to_wide(&map_name);
        let ev_w = to_wide(&event_name);

        let mapped = unsafe {
            CreateFileMappingW(
                INVALID_HANDLE_VALUE,
                sa_ptr,
                PAGE_READWRITE,
                0,
                128,
                PCWSTR(map_w.as_ptr()),
            )
        };
        let already_exists = unsafe { windows::Win32::Foundation::GetLastError() }.0 == 183;
        let Ok(map_handle) = mapped else {
            if !sd.0.is_null() {
                unsafe {
                    windows::Win32::Foundation::LocalFree(Some(
                        windows::Win32::Foundation::HLOCAL(sd.0),
                    ));
                }
            }
            return None;
        };
        let view = unsafe { MapViewOfFile(map_handle, FILE_MAP_ALL_ACCESS, 0, 0, 128) };
        if view.Value.is_null() {
            unsafe {
                let _ = CloseHandle(map_handle);
            }
            if !sd.0.is_null() {
                unsafe {
                    windows::Win32::Foundation::LocalFree(Some(
                        windows::Win32::Foundation::HLOCAL(sd.0),
                    ));
                }
            }
            return None;
        }
        unsafe {
            let st = &*(view.Value as *const StartTapSharedState);
            let valid_existing = already_exists
                && st.magic == START_TAP_SHARED_MAGIC
                && st.version.load(Ordering::Acquire) == START_TAP_SHARED_VERSION;
            if valid_existing {
                self.seq = st.seq.load(Ordering::Acquire).max(1);
            } else {
                std::ptr::write_bytes(view.Value as *mut u8, 0, 128);
                std::ptr::write(view.Value as *mut u32, START_TAP_SHARED_MAGIC);
                st.version.store(START_TAP_SHARED_VERSION, Ordering::Release);
                self.seq = 1;
            }
        }

        let created_ev = unsafe { CreateEventW(sa_ptr, false, false, PCWSTR(ev_w.as_ptr())) };
        if !sd.0.is_null() {
            unsafe {
                windows::Win32::Foundation::LocalFree(Some(
                    windows::Win32::Foundation::HLOCAL(sd.0),
                ));
            }
        }
        let Ok(config_event) = created_ev else {
            unsafe {
                let _ = UnmapViewOfFile(view);
                let _ = CloseHandle(map_handle);
            }
            return None;
        };
        self.map_handle = map_handle;
        self.view = view;
        self.config_event = config_event;
        self.map_name = map_name.clone();
        self.event_name = event_name.clone();
        self.host_pid = host_pid;
        Some((map_name, event_name, rt_pid))
    }

    /// Drives the attach/apply state machine.
    ///
    /// `resolved_pid` lets the Search supervisor hand in a PID it already found
    /// (SearchHost must be enumerated, not looked up by title); `None` makes
    /// the bridge resolve its own host, which is the Start Menu path.
    fn sync(
        &mut self,
        resolved_pid: Option<u32>,
        enable_tap: bool,
        cfg: &StartTapConfigParams,
        force: bool,
    ) {
        if windows_build() < 22000 {
            return;
        }
        if !enable_tap {
            self.restore_only(0);
            return;
        }
        let host_pid = resolved_pid.unwrap_or_else(|| self.current_host_pid());
        if host_pid == 0 {
            if self.host_pid != 0 {
                // Host exited: release its mapping now so a restarted instance
                // is attached cleanly instead of inheriting stale state.
                self.detach_host();
            }
            return;
        }
        if self.host_pid != host_pid {
            // SearchHost is known to restart; treat a PID change as a full
            // re-attach and never reuse the previous instance's shared state.
            self.detach_host();
            self.host_pid = host_pid;
        }
        let Some(dll_path) = resolve_tap_dll_path() else {
            self.dll_missing = true;
            return;
        };
        self.dll_missing = false;
        let Some((map_name, event_name, rt_pid)) = self.ensure_mapping(host_pid) else {
            return;
        };
        let already_attached = self
            .shared()
            .is_some_and(|s| s.tap_attached.load(Ordering::Acquire) != 0);
        if force || self.last_pushed.as_ref() != Some(cfg) || !already_attached {
            let next_seq = self.seq.wrapping_add(1).max(1);
            self.seq = next_seq;
            if let Some(s) = self.shared() {
                s.shutdown.store(0, Ordering::Release);
                s.runtime_pid.store(rt_pid, Ordering::Release);
                s.enabled.store(u32::from(cfg.enabled), Ordering::Release);
                s.style.store(cfg.style, Ordering::Release);
                s.opacity.store(cfg.opacity, Ordering::Release);
                s.corner_radius.store(cfg.corner_radius, Ordering::Release);
                s.size.store(cfg.size, Ordering::Release);
                s.hide_recommended
                    .store(u32::from(cfg.hide_recommended), Ordering::Release);
                s.hide_all_apps
                    .store(u32::from(cfg.hide_all_apps), Ordering::Release);
                s.hide_search
                    .store(u32::from(cfg.hide_search), Ordering::Release);
                s.hide_footer
                    .store(u32::from(cfg.hide_footer), Ordering::Release);
                s.seq.store(next_seq, Ordering::Release);
                if !self.config_event.0.is_null() {
                    unsafe {
                        let _ = SetEvent(self.config_event);
                    }
                }
                self.last_pushed = Some(cfg.clone());
            }
        }
        if already_attached {
            self.init_in_flight = false;
            self.retry_count = 0;
            self.next_retry_at = None;
            return;
        }
        let vtc_active = self
            .shared()
            .is_some_and(|s| s.vtc_calls.load(Ordering::Acquire) > 0);
        let completed = *self.init_result.lock().unwrap();
        if self.init_in_flight {
            if let Some((hr, completed_at)) = completed {
                self.init_in_flight = false;
                if !(hr.is_ok() && vtc_active)
                    && !is_policy_block_hr(hr)
                    && is_transient_xaml_attach_result(hr, completed_at)
                    && self.retry_count < 90
                {
                    let backoff = Duration::from_millis(if self.retry_count < 30 {
                        20
                    } else if self.retry_count < 60 {
                        100
                    } else {
                        250
                    });
                    self.next_retry_at = Some(completed_at + backoff);
                } else {
                    self.next_retry_at = None;
                }
            } else {
                return;
            }
        }
        let pending_retry = *self.init_result.lock().unwrap();
        if let Some((hr, completed_at)) = pending_retry {
            if hr.is_ok() && vtc_active {
                self.next_retry_at = None;
                return;
            }
            if !is_policy_block_hr(hr)
                && is_transient_xaml_attach_result(hr, completed_at)
                && self.retry_count < 90
            {
                let backoff = Duration::from_millis(if self.retry_count < 30 {
                    20
                } else if self.retry_count < 60 {
                    100
                } else {
                    250
                });
                if completed_at.elapsed() >= backoff {
                    self.retry_count += 1;
                    *self.init_result.lock().unwrap() = None;
                    self.next_retry_at = None;
                } else {
                    self.next_retry_at = Some(completed_at + backoff);
                }
            }
        }
        if !self.init_in_flight
            && !self.init_active.load(Ordering::Acquire)
            && self.init_result.lock().unwrap().is_none()
        {
            self.init_in_flight = true;
            self.next_retry_at = None;
            let max_endpoints = if self.retry_count < 20 {
                64
            } else if self.retry_count < 45 {
                256
            } else {
                2000
            };
            // The target field keeps the Start and Search workers distinguishable
            // inside the TAP; the Start Menu host value is unchanged.
            let init_data = format!("start|{map_name}|{event_name}|{}", self.kind.tap_target());
            let slot = Arc::clone(&self.init_result);
            let active_flag = Arc::clone(&self.init_active);
            // Only the Start Menu host has legacy v1..v14 TAP mappings to retire.
            let legacy_handoff = self.kind == StartHostKind::Menu;
            active_flag.store(true, Ordering::Release);
            if std::thread::Builder::new()
                .name(format!("litewall-{}-tap-attach", self.kind.exe_name()))
                .spawn(move || {
                    struct ClearOnDrop(Arc<AtomicBool>);
                    impl Drop for ClearOnDrop {
                        fn drop(&mut self) {
                            self.0.store(false, Ordering::Release);
                        }
                    }
                    let _clear_active = ClearOnDrop(active_flag);
                    if legacy_handoff {
                        shutdown_legacy_start_taps(host_pid);
                    }
                    let hr = invoke_initialize_xaml_diagnostics(
                        host_pid,
                        &dll_path,
                        &init_data,
                        max_endpoints,
                    );
                    *slot.lock().unwrap() = Some((hr, Instant::now()));
                })
                .is_err()
            {
                self.init_active.store(false, Ordering::Release);
                self.init_in_flight = false;
            }
        }
    }

    fn restore_only(&mut self, wait_ms: u64) {
        self.last_pushed = None;
        let next_seq = self.seq.wrapping_add(1).max(1);
        self.seq = next_seq;
        if let Some(s) = self.shared() {
            s.enabled.store(0, Ordering::Release);
            s.hide_recommended.store(0, Ordering::Release);
            s.hide_all_apps.store(0, Ordering::Release);
            s.hide_search.store(0, Ordering::Release);
            s.hide_footer.store(0, Ordering::Release);
            s.seq.store(next_seq, Ordering::Release);
            if !self.config_event.0.is_null() {
                unsafe {
                    let _ = SetEvent(self.config_event);
                }
            }
            if wait_ms > 0 && s.tap_attached.load(Ordering::Acquire) != 0 {
                let deadline = Instant::now() + Duration::from_millis(wait_ms);
                while s.applied_seq.load(Ordering::Acquire) < next_seq
                    && s.tap_attached.load(Ordering::Acquire) != 0
                    && Instant::now() < deadline
                {
                    std::thread::sleep(Duration::from_millis(8));
                }
            }
        }
    }

    /// Asks the in-process TAP worker to exit (unadvise + restore + unload).
    ///
    /// The `seq` bump makes the worker run one last apply with a shutdown
    /// config, so every brush/visibility it changed is restored before it
    /// unadvises and lets Windows unload the DLL. Used on full disable/exit
    /// paths; the resident Start Menu worker keeps its mapping because it is
    /// re-attached without a new injection.
    fn request_worker_shutdown(&mut self) {
        // Update `seq` before borrowing the shared view: `shared()` borrows
        // `self` immutably for the whole block, so mutating `self.seq` inside
        // it would conflict (E0506).
        let next_seq = self.seq.wrapping_add(1).max(1);
        self.seq = next_seq;
        let config_event = self.config_event;
        if let Some(s) = self.shared() {
            s.enabled.store(0, Ordering::Release);
            s.hide_recommended.store(0, Ordering::Release);
            s.hide_all_apps.store(0, Ordering::Release);
            s.hide_search.store(0, Ordering::Release);
            s.hide_footer.store(0, Ordering::Release);
            s.seq.store(next_seq, Ordering::Release);
            s.shutdown.store(1, Ordering::Release);
            if !config_event.0.is_null() {
                unsafe {
                    let _ = SetEvent(config_event);
                }
            }
            if s.tap_attached.load(Ordering::Acquire) != 0 {
                let deadline = Instant::now() + Duration::from_millis(300);
                while s.tap_attached.load(Ordering::Acquire) != 0 && Instant::now() < deadline {
                    std::thread::sleep(Duration::from_millis(8));
                }
            }
        }
        self.last_pushed = None;
    }

    fn cleanup_ipc(&mut self) {
        self.last_pushed = None;
        if !self.config_event.0.is_null() {
            unsafe {
                let _ = CloseHandle(self.config_event);
            }
            self.config_event = HANDLE::default();
        }
        if !self.view.Value.is_null() {
            unsafe {
                let _ = UnmapViewOfFile(self.view);
            }
            self.view = MEMORY_MAPPED_VIEW_ADDRESS::default();
        }
        if !self.map_handle.0.is_null() {
            unsafe {
                let _ = CloseHandle(self.map_handle);
            }
            self.map_handle = HANDLE::default();
        }
        self.map_name.clear();
        self.event_name.clear();
    }

    fn telemetry(&self, enable_tap: bool) -> StartTapTelemetry {
        let mut out = StartTapTelemetry {
            status: TapStatus::Disabled,
            styled_surfaces: 0,
            last_hr: 0,
            vtc_calls: 0,
            vtc_apply_ok: 0,
            diag_advise_hr: 0,
            blur_targets: 0,
            blur_applied: 0,
            reapply_count: 0,
            blur_failures: 0,
        };
        if windows_build() < 22000 {
            out.status = TapStatus::NotNeeded;
            return out;
        }
        if let Some(s) = self.shared() {
            out.styled_surfaces = s.styled_surfaces.load(Ordering::Acquire);
            out.last_hr = s.last_hr.load(Ordering::Acquire);
            out.vtc_calls = s.vtc_calls.load(Ordering::Acquire);
            out.vtc_apply_ok = s.vtc_apply_ok.load(Ordering::Acquire);
            out.diag_advise_hr = s.diag_advise_hr.load(Ordering::Acquire);
            out.blur_targets = s.search_blur_targets.load(Ordering::Acquire);
            out.blur_applied = s.search_blur_applied.load(Ordering::Acquire);
            out.reapply_count = s.search_reapply_count.load(Ordering::Acquire);
            out.blur_failures = s.search_blur_failures.load(Ordering::Acquire);
            if !enable_tap {
                out.status = TapStatus::Disabled;
                return out;
            }
            if s.tap_attached.load(Ordering::Acquire) != 0 {
                out.status = TapStatus::Attached;
                return out;
            }
        } else if !enable_tap {
            out.status = TapStatus::Disabled;
            return out;
        }
        if self.dll_missing {
            out.status = TapStatus::DllMissing;
            return out;
        }
        let vtc_active = out.vtc_calls > 0;
        let init_res = *self.init_result.lock().unwrap();
        if let Some((hr, completed_at)) = init_res {
            if is_policy_block_hr(hr) {
                out.status = TapStatus::PolicyBlocked;
                return out;
            }
            if (hr.is_ok() && vtc_active)
                || (is_transient_xaml_attach_result(hr, completed_at) && self.retry_count < 60)
            {
                out.status = TapStatus::Pending;
                return out;
            }
            if hr.is_err() {
                let code = hr.0;
                if code == -2147467259
                    || code == -2147023728
                    || code == -2147024713
                    || code == -2147024809
                {
                    out.status = TapStatus::SlotBusy;
                } else {
                    out.status = TapStatus::Failed(code);
                }
                return out;
            }
            if completed_at.elapsed() >= Duration::from_millis(3500) {
                out.status = TapStatus::SlotBusy;
                return out;
            }
        }
        out.status = if self.init_in_flight || self.next_retry_at.is_some() || enable_tap {
            TapStatus::Pending
        } else {
            TapStatus::Disabled
        };
        out
    }
}

impl Drop for StartHostTapBridge {
    fn drop(&mut self) {
        self.restore_only(200);
        self.cleanup_ipc();
    }
}

const LEGACY_START_TAP_VERSIONS: &[u32] = &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];

fn shutdown_legacy_start_taps(host_pid: u32) {
    let mut shut_any = false;
    for &legacy_ver in LEGACY_START_TAP_VERSIONS {
        let map_w = to_wide(&format!("Local\\LiteWallStartTap-v{legacy_ver}-{host_pid}"));
        let evt_w = to_wide(&format!("Local\\LiteWallStartTapEvt-v{legacy_ver}-{host_pid}"));
        unsafe {
            let Ok(map) = OpenFileMappingW(FILE_MAP_ALL_ACCESS.0, false, PCWSTR(map_w.as_ptr()))
            else {
                continue;
            };
            let view = MapViewOfFile(map, FILE_MAP_ALL_ACCESS, 0, 0, 128);
            if view.Value.is_null() {
                let _ = CloseHandle(map);
                continue;
            }
            let st = &*(view.Value as *const StartTapSharedState);
            if st.magic == START_TAP_SHARED_MAGIC
                && st.version.load(Ordering::Acquire) == legacy_ver
            {
                shut_any = true;
                st.enabled.store(0, Ordering::Release);
                st.shutdown.store(1, Ordering::Release);
                st.seq.fetch_add(1, Ordering::AcqRel);
                if let Ok(ev) = OpenEventW(
                    EVENT_MODIFY_STATE | SYNCHRONIZATION_SYNCHRONIZE,
                    false,
                    PCWSTR(evt_w.as_ptr()),
                ) {
                    let _ = SetEvent(ev);
                    let _ = CloseHandle(ev);
                }
                let deadline = Instant::now() + Duration::from_millis(1500);
                while st.tap_attached.load(Ordering::Acquire) != 0 && Instant::now() < deadline {
                    std::thread::sleep(Duration::from_millis(12));
                }
            }
            let _ = UnmapViewOfFile(view);
            let _ = CloseHandle(map);
        }
    }
    if shut_any {
        std::thread::sleep(Duration::from_millis(100));
    }
}

// ---------- SearchHost.exe supervisor ----------

/// `FindWindowW` only reports one CoreWindow per title, so SearchHost is
/// enumerated explicitly. On Windows 11 the flyout is a
/// `Windows.UI.Core.CoreWindow` titled "Search"; the process check keeps us
/// from ever touching a third-party window that happens to share the title.
fn search_host_window_pid() -> u32 {
    struct Ctx {
        found_pid: u32,
    }
    unsafe extern "system" fn cb(hwnd: HWND, lparam: LPARAM) -> BOOL {
        let ctx = &mut *(lparam.0 as *mut Ctx);
        if ctx.found_pid != 0 {
            return BOOL(0);
        }
        let mut pid = 0u32;
        GetWindowThreadProcessId(hwnd, Some(&mut pid));
        if pid == 0 {
            return BOOL(1);
        }
        let mut class_buf = [0u16; 64];
        let class_len = GetClassNameW(hwnd, &mut class_buf);
        if class_len <= 0 {
            return BOOL(1);
        }
        if !String::from_utf16_lossy(&class_buf[..class_len as usize])
            .eq_ignore_ascii_case("Windows.UI.Core.CoreWindow")
        {
            return BOOL(1);
        }
        // Verify the owning process really is SearchHost.exe; CoreWindow is a
        // generic class shared by many shell processes (Start, lock screen...).
        let mut own_session = 0u32;
        let _ = ProcessIdToSessionId(GetCurrentProcessId(), &mut own_session);
        let mut sess = u32::MAX;
        let session_ok =
            ProcessIdToSessionId(pid, &mut sess).is_ok() && sess == own_session;
        if session_ok && process_name_matches(pid, "SearchHost.exe") {
            ctx.found_pid = pid;
            return BOOL(0);
        }
        BOOL(1)
    }
    let mut ctx = Ctx { found_pid: 0 };
    unsafe {
        let _ = EnumWindows(Some(cb), LPARAM(&mut ctx as *mut Ctx as isize));
    }
    ctx.found_pid
}

/// Checks a PID's executable name without opening the process, so it works for
/// AppContainer hosts we would not otherwise have rights to.
fn process_name_matches(pid: u32, expected: &str) -> bool {
    unsafe {
        let Ok(snap) = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0) else {
            return false;
        };
        let mut entry = PROCESSENTRY32W {
            dwSize: std::mem::size_of::<PROCESSENTRY32W>() as u32,
            ..Default::default()
        };
        let mut matched = false;
        if Process32FirstW(snap, &mut entry).is_ok() {
            loop {
                if entry.th32ProcessID == pid {
                    let nul = entry
                        .szExeFile
                        .iter()
                        .position(|&c| c == 0)
                        .unwrap_or(entry.szExeFile.len());
                    let name = String::from_utf16_lossy(&entry.szExeFile[..nul]);
                    matched = name.eq_ignore_ascii_case(expected);
                    break;
                }
                if Process32NextW(snap, &mut entry).is_err() {
                    break;
                }
            }
        }
        let _ = CloseHandle(snap);
        matched
    }
}

/// Owns the SearchHost attach slot. Unlike the Start Menu host (which is
/// long-lived), SearchHost can exit and be replaced at any moment, so this
/// wrapper re-resolves the process on every poll and tears the slot down as
/// soon as the attached PID disappears.
struct SearchHostBridge {
    bridge: StartHostTapBridge,
    attached_pid: u32,
}

impl Default for SearchHostBridge {
    fn default() -> Self {
        Self::new()
    }
}

impl SearchHostBridge {
    fn new() -> Self {
        Self {
            bridge: StartHostTapBridge::new(StartHostKind::Search),
            attached_pid: 0,
        }
    }

    fn reset_retries(&mut self) {
        self.bridge.reset_retries();
    }

    fn sync(&mut self, enable_tap: bool, cfg: &StartTapConfigParams, force: bool) {
        let live_pid = if enable_tap && windows_build() >= 22000 {
            search_host_window_pid()
        } else {
            0
        };
        if self.attached_pid != 0 && self.attached_pid != live_pid {
            // The instance we were attached to is gone (or Windows replaced it
            // with a new one). Drop the mapping before touching the new PID so
            // the TAP never reads a half-reset shared state.
            self.bridge.detach_host();
            self.attached_pid = 0;
        }
        if live_pid != 0 {
            self.attached_pid = live_pid;
        }
        self.bridge.sync(Some(live_pid), enable_tap, cfg, force);
    }

    fn restore_only(&mut self, wait_ms: u64) {
        self.bridge.restore_only(wait_ms);
    }

    fn telemetry(&self, enable_tap: bool) -> StartTapTelemetry {
        self.bridge.telemetry(enable_tap)
    }

    fn request_worker_shutdown(&mut self) {
        self.bridge.request_worker_shutdown();
    }
}

pub struct StartMenuController {
    menu: StartHostTapBridge,
    search: SearchHostBridge,
    active: bool,
    tap_wanted: bool,
    search_wanted: bool,
    last_style: String,
    last_size: String,
    last_opacity: u8,
    force_reapply: bool,
}

impl Default for StartMenuController {
    fn default() -> Self {
        Self::new()
    }
}

impl StartMenuController {
    pub fn new() -> Self {
        Self {
            menu: StartHostTapBridge::new(StartHostKind::Menu),
            search: SearchHostBridge::new(),
            active: false,
            tap_wanted: false,
            search_wanted: false,
            last_style: "clear".into(),
            last_size: "compact".into(),
            last_opacity: 0,
            force_reapply: false,
        }
    }

    pub fn mark_force_reapply(&mut self) {
        self.force_reapply = true;
    }

    pub fn reset_tap_retries(&mut self) {
        self.menu.reset_retries();
        self.search.reset_retries();
    }

    pub fn apply(&mut self, settings: &StartMenuSettings) {
        if !settings.enabled || !settings.win11_xaml_tap || windows_build() < 22000 {
            if self.active || self.tap_wanted || self.search_wanted {
                self.restore_live();
            }
            self.active = false;
            self.tap_wanted = false;
            self.search_wanted = false;
            self.last_style = settings.style.clone();
            self.last_size = settings.size.clone();
            self.last_opacity = settings.opacity;
            self.force_reapply = false;
            return;
        }
        self.active = true;
        self.tap_wanted = true;
        self.search_wanted = settings.style_search_host;
        self.last_style = settings.style.clone();
        self.last_size = settings.size.clone();
        self.last_opacity = settings.opacity;
        let force = std::mem::take(&mut self.force_reapply);
        let params = StartTapConfigParams::from_settings(settings);
        self.menu.sync(None, true, &params, force);
        // Search styling follows the same toggle, with an optional sub-toggle.
        // When disabled we push a zeroed config rather than killing the worker so
        // the resident TAP can restore brushes and stay ready for re-enabling.
        self.search.sync(self.search_wanted, &params, force);
    }

    pub fn restore_live(&mut self) {
        self.restore_with_wait(0);
    }

    pub fn restore(&mut self) {
        self.restore_with_wait(200);
    }

    fn restore_with_wait(&mut self, wait_ms: u64) {
        self.menu.restore_only(wait_ms);
        // Restoring brushes does not unload the DLL from SearchHost. On a full
        // disable/exit also tell its worker to shut down so Windows can release
        // the module; a resident Start Menu worker keeps its mapping because it
        // is re-attached without a new injection.
        self.search.restore_only(wait_ms);
        if wait_ms > 0 {
            self.search.request_worker_shutdown();
        }
        self.active = false;
        self.tap_wanted = false;
        self.search_wanted = false;
        self.force_reapply = false;
        self.last_opacity = 0;
    }

    /// True while the SearchHost slot is wanted but not yet attached. The
    /// runtime keeps polling during this window because SearchHost starts
    /// lazily (and restarts) independently of the Start Menu host.
    pub fn search_pending(&self) -> bool {
        if !self.active || !self.search_wanted {
            return false;
        }
        let telem = self.search.telemetry(true);
        !matches!(telem.status, TapStatus::Attached)
    }

    /// Aggregated Start + Search state. The menu host is the reported status
    /// (it is the primary surface) unless only the Search flyout is attached;
    /// styled surfaces add up across both trees so polling sees progress.
    fn hosts_summary(&self) -> (StartTapTelemetry, StartTapTelemetry) {
        let menu = self.menu.telemetry(self.tap_wanted);
        let search = self.search.telemetry(self.search_wanted);
        (menu, search)
    }

    /// Decides which host's telemetry is reported. The Search flyout is the
    /// primary surface only when it is attached and the Start Menu host is not
    /// (or is idle). Shared by `status_signature` and `status_json` so the
    /// status string and its telemetry fields can never disagree.
    fn search_is_primary(menu: &StartTapTelemetry, search: &StartTapTelemetry) -> bool {
        if matches!(menu.status, TapStatus::Attached) {
            return false;
        }
        matches!(search.status, TapStatus::Attached)
            || matches!(menu.status, TapStatus::Disabled | TapStatus::NotNeeded)
    }

    fn primary_status(menu: &StartTapTelemetry, search: &StartTapTelemetry) -> TapStatus {
        if Self::search_is_primary(menu, search) {
            search.status
        } else {
            menu.status
        }
    }

    /// Returns a zero-allocation summary signature for the runtime polling loop.
    pub fn status_signature(&self) -> (bool, TapStatus, u32, u8) {
        let build = windows_build();
        let (menu, search) = self.hosts_summary();
        let styled = menu.styled_surfaces.saturating_add(search.styled_surfaces);
        let style_tag = match self.last_style.as_str() {
            "glass" => 1,
            "prism" | "obsidian" => 2,
            _ => 0,
        };
        (
            self.active && build >= 22000,
            Self::primary_status(&menu, &search),
            styled,
            style_tag,
        )
    }

    pub fn status_json(&self) -> Json {
        let build = windows_build();
        let (menu_telem, search_telem) = self.hosts_summary();
        let tap_status = Self::primary_status(&menu_telem, &search_telem);
        let telem = if Self::search_is_primary(&menu_telem, &search_telem) {
            &search_telem
        } else {
            &menu_telem
        };
        let surfaces = menu_telem
            .styled_surfaces
            .saturating_add(search_telem.styled_surfaces);
        let style_name = match self.last_style.as_str() {
            "glass" => "Glass",
            "prism" | "obsidian" => "Prism",
            _ => "Clear",
        };
        let style_label = if self.last_opacity == 0 {
            style_name.to_string()
        } else {
            format!("{style_name} ({}%)", self.last_opacity)
        };
        let size_label = match self.last_size.as_str() {
            "standard" => "Standard",
            "wide" => "Wide",
            _ => "Compact",
        };
        let note = if build < 22000 {
            "Windows 11 required · Native Windows 10 Start Menu is kept".to_string()
        } else if !self.active {
            "Default Windows Start Menu".to_string()
        } else {
            match tap_status {
                TapStatus::Attached => {
                    if surfaces > 0 {
                        format!("Active · {style_label} · {size_label}")
                    } else {
                        "Open Start once to apply layout".to_string()
                    }
                }
                TapStatus::SlotBusy => {
                    "Paused — another Start Menu styler is active".to_string()
                }
                TapStatus::PolicyBlocked => {
                    "Paused — blocked by Smart App Control (unsigned helper)".to_string()
                }
                TapStatus::DllMissing => "LiteWallpaper.TaskbarTap.dll missing".to_string(),
                TapStatus::Pending => "Waiting for Windows 11 Start Menu...".to_string(),
                TapStatus::Failed(hr) => format!("Attach failed (HRESULT=0x{:08X})", hr as u32),
                TapStatus::Disabled | TapStatus::NotNeeded => {
                    "Default Windows Start Menu".to_string()
                }
            }
        };
        let mut obj = Json::object();
        obj.set("enabled", self.active && build >= 22000)
            .set("style", self.last_style.clone())
            .set("size", self.last_size.clone())
            .set("tap_status", tap_status.as_str())
            .set("styled_surfaces", f64::from(surfaces))
            .set("tap_last_hr", f64::from(telem.last_hr))
            .set("vtc_calls", f64::from(telem.vtc_calls))
            .set("vtc_apply_ok", f64::from(telem.vtc_apply_ok))
            .set("diag_advise_hr", f64::from(telem.diag_advise_hr))
            .set("host_pid", f64::from(self.menu.host_pid))
            .set(
                "search_enabled",
                self.search_wanted && self.active && build >= 22000,
            )
            .set("search_host_pid", f64::from(self.search.bridge.host_pid))
            .set("search_tap_status", search_telem.status.as_str())
            .set(
                "search_styled_surfaces",
                f64::from(search_telem.styled_surfaces),
            )
            // Search blur diagnostics: targets = AppBorder/etc. seen,
            // applied = blur brushes set, reapply = tree-change re-applies,
            // failures = composition/brush assignment failures.
            .set("search_blur_targets", f64::from(search_telem.blur_targets))
            .set("search_blur_applied", f64::from(search_telem.blur_applied))
            .set("search_reapply_count", f64::from(search_telem.reapply_count))
            .set("search_blur_failures", f64::from(search_telem.blur_failures))
            .set("status_note", note)
            .set("windows_build", f64::from(build));
        obj
    }
}

impl Drop for StartMenuController {
    fn drop(&mut self) {
        if self.active || self.tap_wanted || self.search_wanted {
            self.restore();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn start_shared_state_matches_tap_dll_contract() {
        assert_eq!(std::mem::size_of::<StartTapSharedState>(), 128);
        assert_eq!(std::mem::offset_of!(StartTapSharedState, shutdown), 48);
        assert_eq!(std::mem::offset_of!(StartTapSharedState, tap_attached), 52);
        assert_eq!(std::mem::offset_of!(StartTapSharedState, styled_surfaces), 56);
        assert_eq!(std::mem::offset_of!(StartTapSharedState, applied_seq), 60);
        assert_eq!(std::mem::offset_of!(StartTapSharedState, runtime_pid), 68);
        assert_eq!(std::mem::offset_of!(StartTapSharedState, diag_advise_hr), 80);
        // Search diagnostics live in the former reserved tail.
        assert_eq!(
            std::mem::offset_of!(StartTapSharedState, search_blur_targets),
            84
        );
        assert_eq!(
            std::mem::offset_of!(StartTapSharedState, search_blur_applied),
            88
        );
        assert_eq!(
            std::mem::offset_of!(StartTapSharedState, search_reapply_count),
            92
        );
        assert_eq!(
            std::mem::offset_of!(StartTapSharedState, search_blur_failures),
            96
        );
    }

    #[test]
    fn start_and_search_hosts_use_distinct_ipc_names_and_targets() {
        assert_eq!(StartHostKind::Menu.tap_target(), "menu");
        assert_eq!(StartHostKind::Search.tap_target(), "search");
        assert_ne!(
            StartHostKind::Menu.map_prefix(),
            StartHostKind::Search.map_prefix()
        );
        assert_ne!(
            StartHostKind::Menu.event_prefix(),
            StartHostKind::Search.event_prefix()
        );
        assert!(!StartHostKind::Menu.app_container_host());
        assert!(StartHostKind::Search.app_container_host());
        assert_eq!(StartHostKind::Menu.core_window_title(), "Start");
        assert_eq!(StartHostKind::Search.core_window_title(), "Search");
        assert_eq!(StartHostKind::Menu.exe_name(), "StartMenuExperienceHost.exe");
        assert_eq!(StartHostKind::Search.exe_name(), "SearchHost.exe");
    }

    #[test]
    fn search_bridge_detach_clears_history() {
        let mut b = StartHostTapBridge::new(StartHostKind::Search);
        b.host_pid = 1234;
        b.retry_count = 7;
        b.last_snapshot_at = Some(Instant::now());
        b.detach_host();
        assert_eq!(b.host_pid, 0);
        assert_eq!(b.retry_count, 0);
        assert!(b.last_snapshot_at.is_none());
    }

    #[test]
    fn start_menu_controller_status_shape_is_valid() {
        let ctrl = StartMenuController::new();
        let st = ctrl.status_json();
        assert_eq!(st.bool_field("enabled"), Some(false));
        assert!(st.str_field("status_note").is_some());
        assert!(st.str_field("tap_status").is_some());
        assert_eq!(st.num_field("styled_surfaces"), Some(0.0));
        assert_eq!(st.bool_field("search_enabled"), Some(false));
        assert_eq!(st.num_field("search_host_pid"), Some(0.0));
    }

    #[test]
    fn start_menu_retry_backoff_clears_init_result_without_deadlock() {
        let mut bridge = StartHostTapBridge::new(StartHostKind::Menu);
        *bridge.init_result.lock().unwrap() = Some((
            HRESULT(-2147023728),
            Instant::now() - Duration::from_secs(1),
        ));
        let pending_retry = *bridge.init_result.lock().unwrap();
        if let Some((hr, completed_at)) = pending_retry {
            if is_transient_xaml_attach_result(hr, completed_at) {
                *bridge.init_result.lock().unwrap() = None;
                bridge.retry_count += 1;
            }
        }
        assert!(bridge.init_result.lock().unwrap().is_none());
        assert_eq!(bridge.retry_count, 1);
    }

    #[test]
    fn start_reset_retries_preserves_inflight_while_attach_thread_active() {
        let mut bridge = StartHostTapBridge::new(StartHostKind::Menu);
        bridge.init_in_flight = true;
        bridge.retry_count = 4;
        bridge.next_retry_at = Some(Instant::now() + Duration::from_secs(1));
        bridge.init_active.store(true, Ordering::Release);
        bridge.reset_retries();
        assert!(bridge.init_in_flight);
        assert_eq!(bridge.retry_count, 0);
        assert!(bridge.next_retry_at.is_none());

        bridge.init_active.store(false, Ordering::Release);
        bridge.reset_retries();
        assert!(!bridge.init_in_flight);
    }
}
