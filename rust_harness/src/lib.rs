#![forbid(unsafe_code)]

//! Safe `#![forbid(unsafe_code)]` Rust harness bridging:
//! 1. Direct Cargo crate `vm-memory` (`third_party/vm-memory`, `backend-mmap`, 0 edits)
//! 2. Verbatim build.rs-extracted `virtio-queue` (`DescriptorChain`, `AvailIter::new`)
//! 3. Verbatim build.rs-extracted Firecracker `TokenBucket` (`rate_limiter/mod.rs`)

pub mod logger {
    #[macro_export]
    macro_rules! fc_noop_error {
        ($($arg:tt)*) => {};
    }
    pub use crate::fc_noop_error as error;
}

pub mod virtio_upstream {
    use std::mem::size_of;
    use std::num::Wrapping;
    use std::ops::Deref;

    use vm_memory::{Address, Bytes, GuestAddress, GuestMemoryMmap};

    pub const VRING_DESC_F_NEXT: u16 = 1;
    pub const VRING_DESC_F_WRITE: u16 = 2;
    pub const VRING_DESC_F_INDIRECT: u16 = 4;
    pub const VRING_DESC_ALIGN_SIZE: u32 = 16;

    #[derive(Debug, PartialEq, Eq)]
    pub enum Error {
        InvalidIndirectDescriptor,
        InvalidIndirectDescriptorTable,
        InvalidAvailRingIndex,
        InvalidSize,
        InvalidMaxSize,
        InvalidChain,
    }

    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    #[repr(C)]
    pub struct Descriptor {
        addr: u64,
        len: u32,
        flags: u16,
        next: u16,
    }

    impl Descriptor {
        pub fn new(addr: u64, len: u32, flags: u16, next: u16) -> Self {
            Self {
                addr,
                len,
                flags,
                next,
            }
        }

        pub fn addr(&self) -> GuestAddress {
            GuestAddress(self.addr)
        }

        pub fn len(&self) -> u32 {
            self.len
        }

        pub fn is_empty(&self) -> bool {
            self.len == 0
        }

        pub fn flags(&self) -> u16 {
            self.flags
        }

        pub fn next(&self) -> u16 {
            self.next
        }

        pub fn refers_to_indirect_table(&self) -> bool {
            self.flags & VRING_DESC_F_INDIRECT != 0
        }

        pub fn has_next(&self) -> bool {
            self.flags & VRING_DESC_F_NEXT != 0
        }

        pub fn is_write_only(&self) -> bool {
            self.flags & VRING_DESC_F_WRITE != 0
        }

        pub fn to_le_bytes(&self) -> [u8; 16] {
            let mut out = [0u8; 16];
            out[0..8].copy_from_slice(&self.addr.to_le_bytes());
            out[8..12].copy_from_slice(&self.len.to_le_bytes());
            out[12..14].copy_from_slice(&self.flags.to_le_bytes());
            out[14..16].copy_from_slice(&self.next.to_le_bytes());
            out
        }

        pub fn from_le_bytes(b: [u8; 16]) -> Self {
            Self {
                addr: u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
                len: u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
                flags: u16::from_le_bytes([b[12], b[13]]),
                next: u16::from_le_bytes([b[14], b[15]]),
            }
        }
    }

    pub trait SafePod: Sized {
        fn read_from_mem(mem: &GuestMemoryMmap, addr: GuestAddress) -> Result<Self, ()>;
    }

    impl SafePod for Descriptor {
        fn read_from_mem(mem: &GuestMemoryMmap, addr: GuestAddress) -> Result<Self, ()> {
            let mut buf = [0u8; 16];
            mem.read_slice(&mut buf, addr).map_err(|_| ())?;
            Ok(Descriptor::from_le_bytes(buf))
        }
    }

    pub trait GuestMemory {
        fn read_obj<T: SafePod>(&self, addr: GuestAddress) -> Result<T, ()>;
    }

    pub struct SafeGuestMem<'a>(pub &'a GuestMemoryMmap);

    impl<'a> GuestMemory for SafeGuestMem<'a> {
        fn read_obj<T: SafePod>(&self, addr: GuestAddress) -> Result<T, ()> {
            T::read_from_mem(self.0, addr)
        }
    }

    #[derive(Debug)]
    pub struct Queue {
        pub desc_table: GuestAddress,
        pub avail_ring: GuestAddress,
        pub size: u16,
        pub next_avail: Wrapping<u16>,
    }

    // Verbatim extracted upstream `DescriptorChain` (`virtio-queue/src/chain.rs`)
    #[allow(dead_code, clippy::all)]
    mod extracted_chain_inner {
        use super::*;
        include!(concat!(env!("OUT_DIR"), "/extracted_virtio_chain.rs"));

        pub fn make_chain<M>(
            mem: M,
            desc_table: GuestAddress,
            queue_size: u16,
            head_index: u16,
        ) -> DescriptorChain<M>
        where
            M: Deref,
            M::Target: GuestMemory,
        {
            DescriptorChain::new(mem, desc_table, queue_size, head_index)
        }
    }

    // Verbatim extracted upstream `AvailIter::new` (`virtio-queue/src/queue.rs`)
    #[allow(dead_code, clippy::all)]
    mod extracted_avail_inner {
        use super::*;
        include!(concat!(env!("OUT_DIR"), "/extracted_virtio_avail.rs"));

        pub fn check_avail_iter<'b, M>(
            mem: M,
            idx: Wrapping<u16>,
            queue: &'b mut Queue,
        ) -> Result<AvailIter<'b, M>, Error>
        where
            M: Deref,
            M::Target: GuestMemory,
        {
            AvailIter::new(mem, idx, queue)
        }
    }

    pub use extracted_avail_inner::check_avail_iter;
    pub use extracted_chain_inner::{make_chain, DescriptorChain};
}

pub mod rate_limiter_upstream {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::{Duration, Instant};

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct MockClock {
        base: Instant,
        elapsed_ns: Rc<Cell<u128>>,
    }

    impl MockClock {
        pub fn new() -> Self {
            Self {
                base: Instant::now(),
                elapsed_ns: Rc::new(Cell::new(0)),
            }
        }

        pub fn advance_ns(&self, ns: u64) {
            self.elapsed_ns
                .set(self.elapsed_ns.get().saturating_add(u128::from(ns)));
        }

        pub fn now(&self) -> Instant {
            let total = self.elapsed_ns.get();
            let secs = (total / 1_000_000_000) as u64;
            let nanos = (total % 1_000_000_000) as u32;
            self.base + Duration::new(secs, nanos)
        }
    }

    impl Default for MockClock {
        fn default() -> Self {
            Self::new()
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Clock {
        Real,
        Mock(MockClock),
    }

    impl Clock {
        pub fn now(&self) -> Instant {
            match self {
                Clock::Real => Instant::now(),
                Clock::Mock(c) => c.now(),
            }
        }
    }

    // Verbatim extracted upstream `TokenBucket` (`firecracker/src/vmm/src/rate_limiter/mod.rs`)
    #[allow(dead_code, clippy::all)]
    mod extracted_tb_inner {
        use super::*;
        include!(concat!(env!("OUT_DIR"), "/extracted_token_bucket.rs"));

        pub fn new_with_mock_clock(
            size: u64,
            one_time_burst: u64,
            complete_refill_time_ms: u64,
            clock: &MockClock,
        ) -> Option<TokenBucket> {
            TokenBucket::new_with_clock(
                size,
                one_time_burst,
                complete_refill_time_ms,
                Clock::Mock(clock.clone()),
            )
        }
    }

    pub use extracted_tb_inner::{new_with_mock_clock, BucketReduction, TokenBucket};
}
