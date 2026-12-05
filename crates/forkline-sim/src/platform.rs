//! Runtime shims for targets where `std` threading and clocks are unavailable.
//!
//! `wasm32-unknown-unknown` panics on `std::thread` spawn and on
//! `std::time::Instant::now` / `SystemTime::now`. Native builds re-export `std`.

#[cfg(not(target_arch = "wasm32"))]
mod native {
    pub use std::thread::{Scope, ScopedJoinHandle, scope};
    pub use std::time::Instant;

    pub fn available_parallelism_or(default: usize) -> usize {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(default)
    }

    pub fn unix_secs() -> u64 {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0)
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub use native::*;

#[cfg(target_arch = "wasm32")]
mod wasm {
    use std::marker::PhantomData;
    use std::ops::{Add, Sub};
    use std::sync::OnceLock;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::Duration;

    /// Optional embedder clock (`performance.now()` mapped to nanoseconds).
    ///
    /// When unset, [`Instant::now`] reads a process-global counter that advances
    /// 1_000 ns per call. Wall-clock budgets then behave like call counts
    /// (1 µs of "time" per `now()`).
    static CLOCK: OnceLock<fn() -> u64> = OnceLock::new();
    static FALLBACK_NS: AtomicU64 = AtomicU64::new(0);

    /// Install `f` as the monotonic nanosecond clock. Later calls are ignored.
    pub fn set_wasm_clock_ns(f: fn() -> u64) {
        let _ = CLOCK.set(f);
    }

    fn read_ns() -> u64 {
        if let Some(f) = CLOCK.get() {
            f()
        } else {
            FALLBACK_NS.fetch_add(1_000, Ordering::Relaxed)
        }
    }

    /// Monotonic timestamp. See [`CLOCK`] for the wasm time source.
    #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Instant(u64 /* ns */);

    impl Instant {
        pub fn now() -> Self {
            Self(read_ns())
        }

        pub fn elapsed(&self) -> Duration {
            Duration::from_nanos(read_ns().saturating_sub(self.0))
        }

        /// Saturating: a later `earlier` yields [`Duration::ZERO`].
        pub fn duration_since(&self, earlier: Instant) -> Duration {
            Duration::from_nanos(self.0.saturating_sub(earlier.0))
        }

        pub fn checked_add(&self, d: Duration) -> Option<Instant> {
            let ns = u64::try_from(d.as_nanos()).ok()?;
            self.0.checked_add(ns).map(Instant)
        }
    }

    impl Add<Duration> for Instant {
        type Output = Instant;

        fn add(self, d: Duration) -> Instant {
            self.checked_add(d)
                .expect("overflow when adding duration to instant")
        }
    }

    impl Sub<Instant> for Instant {
        type Output = Duration;

        fn sub(self, earlier: Instant) -> Duration {
            self.duration_since(earlier)
        }
    }

    /// Workers in this crate pull jobs from shared counters, so running each
    /// spawned closure inline on the caller preserves the result.
    pub struct Scope<'scope, 'env: 'scope>(PhantomData<(&'scope (), &'env ())>);

    impl<'scope, 'env> Scope<'scope, 'env> {
        pub fn spawn<F, T>(&'scope self, f: F) -> ScopedJoinHandle<'scope, T>
        where
            F: FnOnce() -> T + 'scope,
        {
            ScopedJoinHandle(f(), PhantomData)
        }
    }

    pub struct ScopedJoinHandle<'scope, T>(T, PhantomData<&'scope ()>);

    impl<'scope, T> ScopedJoinHandle<'scope, T> {
        pub fn join(self) -> std::thread::Result<T> {
            Ok(self.0)
        }
    }

    pub fn scope<'env, F, T>(f: F) -> T
    where
        F: for<'scope> FnOnce(&'scope Scope<'scope, 'env>) -> T,
    {
        f(&Scope(PhantomData))
    }

    pub fn available_parallelism_or(_default: usize) -> usize {
        1
    }

    pub fn unix_secs() -> u64 {
        0
    }
}

#[cfg(target_arch = "wasm32")]
pub use wasm::*;

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn scope_spawns_four_workers_and_joins_in_order() {
        let out = scope(|s| {
            let h0 = s.spawn(|| 0);
            let h1 = s.spawn(|| 1);
            let h2 = s.spawn(|| 2);
            let h3 = s.spawn(|| 3);
            vec![
                h0.join().unwrap(),
                h1.join().unwrap(),
                h2.join().unwrap(),
                h3.join().unwrap(),
            ]
        });
        assert_eq!(out, vec![0, 1, 2, 3]);
    }

    #[test]
    fn instant_add_is_after_now() {
        assert!(Instant::now() + Duration::from_millis(5) > Instant::now());
    }

    #[test]
    fn available_parallelism_is_at_least_one() {
        assert!(available_parallelism_or(3) >= 1);
    }
}
