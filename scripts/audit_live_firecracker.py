#!/usr/bin/env python3
"""Defensive-only comment-stripped live upstream surface audit for FirecrackerCodeCert.

Audits pinned read-only upstream HEAD files across `rust-vmm/vm-memory`,
`rust-vmm/vm-virtio` (`virtio-queue`), and `firecracker-microvm/firecracker`
(`rate_limiter`, `seccomp`, `seccompiler`) plus `c_seccomp_harness/seccomp_bpf_parity.c`.
Computes `auto_embargo_latched = (unpatched_findings > 0)` fail-closed (never hardcoded).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.trust_audit import (  # noqa: E402
    strip_c_comments_and_mask_literals,
    strip_rust_comments_and_mask_literals,
)

SURFACE_CHECKS: tuple[dict[str, Any], ...] = (
    {
        "id": "S01_VMMEM_CHECKED_ADD",
        "pillar": "P1",
        "file": "third_party/vm-memory/src/address.rs",
        "lang": "rust",
        "required_substrings": ["self.0.checked_add(other).map($T)", "self.0.checked_sub(base.0)"],
        "description": "vm-memory GuestAddress::checked_add & checked_offset_from use overflow-checked arithmetic",
    },
    {
        "id": "S02_VMMEM_REGION_OVERFLOW",
        "pillar": "P1",
        "file": "third_party/vm-memory/src/mmap/mod.rs",
        "lang": "rust",
        "required_substrings": ["checked_add(mapping.size() as u64)"],
        "description": "GuestRegionMmap::with_arc rejects guest_base + size u64 overflow",
    },
    {
        "id": "S03_VMMEM_OVERLAP_REJECT",
        "pillar": "P1",
        "file": "third_party/vm-memory/src/region.rs",
        "lang": "rust",
        "required_substrings": ["MemoryRegionOverlap", "UnsortedMemoryRegions", "base.checked_add(offset as u64)"],
        "description": "GuestRegionCollection enforces sorted non-overlapping regions and checked offsets",
    },
    {
        "id": "S04_VIRTIO_CHAIN_TTL",
        "pillar": "P2",
        "file": "third_party/vm-virtio/virtio-queue/src/chain.rs",
        "lang": "rust",
        "required_substrings": ["self.ttl == 0 || self.next_index >= self.queue_size", "self.ttl -= 1;", "yielded_bytes.checked_add(desc.len())"],
        "description": "DescriptorChain enforces TTL cycle bound, OOB index rejection, and 2^32 total-bytes bound",
    },
    {
        "id": "S05_VIRTIO_INDIRECT_NON_NESTED",
        "pillar": "P3",
        "file": "third_party/vm-virtio/virtio-queue/src/chain.rs",
        "lang": "rust",
        "required_substrings": ["if self.is_indirect {", "Error::InvalidIndirectDescriptor", "VRING_DESC_ALIGN_SIZE - 1", "u32::from(u16::MAX)"],
        "description": "switch_to_indirect_table blocks nested VRING_DESC_F_INDIRECT, enforces 16-byte alignment and u16 table cap",
    },
    {
        "id": "S06_VIRTIO_AVAIL_WRAP_AND_POW2",
        "pillar": "P3",
        "file": "third_party/vm-virtio/virtio-queue/src/queue.rs",
        "lang": "rust",
        "required_substrings": ["(idx - queue.next_avail).0 > queue.size", "InvalidAvailRingIndex", "(size & (size - 1)) != 0"],
        "description": "AvailIter::new bounds Wrapping<u16> pending count <= queue_size and Queue enforces power-of-two size",
    },
    {
        "id": "S07_FIRECRACKER_TOKEN_BUCKET_CLAMP",
        "pillar": "P4",
        "file": "third_party/firecracker/src/vmm/src/rate_limiter/mod.rs",
        "lang": "rust",
        "required_substrings": [
            "if size == 0 || complete_refill_time_ms == 0",
            "complete_refill_time_ms.checked_mul(NANOSEC_IN_ONE_MILLISEC)?",
            "std::cmp::min(self.budget.saturating_add(tokens), self.size)",
            "self.initial_one_time_burst",
        ],
        "description": "Firecracker TokenBucket clamps budget <= size and burst <= initial_one_time_burst with checked refill_ns",
    },
    {
        "id": "S08_FIRECRACKER_SECCOMP_LIMITS",
        "pillar": "P4",
        "file": "third_party/firecracker/src/vmm/src/seccomp.rs",
        "lang": "rust",
        "required_substrings": ["BPF_MAX_LEN: usize = 4096", "DESERIALIZATION_BYTES_LIMIT: usize = 100_000", "PR_SET_NO_NEW_PRIVS"],
        "description": "Firecracker VMM enforces BPF_MAX_LEN <= 4096, deserialization DoS cap, and PR_SET_NO_NEW_PRIVS",
    },
    {
        "id": "S09_FIRECRACKER_SECCOMP_JSON_FAIL_CLOSED",
        "pillar": "P4",
        "file": "third_party/firecracker/resources/seccomp/x86_64-unknown-linux-musl.json",
        "lang": "json",
        "required_substrings": [],
        "description": "All Firecracker x86_64 production seccomp profiles enforce fail-closed default_action != allow",
    },
    {
        "id": "S10_C11_SECCOMP_BPF_KILL_FALLBACK",
        "pillar": "P4",
        "file": "c_seccomp_harness/seccomp_bpf_parity.c",
        "lang": "c",
        "required_substrings": ["expected_arch", "SECCOMP_RET_KILL_PROCESS", "SECCOMP_RET_ALLOW"],
        "description": "C11 Linux <linux/seccomp.h> BPF harness compiles arch check and fail-closed KILL_PROCESS default",
    },
)


def run_live_audit(repo_root: Path) -> dict[str, Any]:
    repo = Path(repo_root).resolve()
    results: list[dict[str, Any]] = []
    missing_files: list[str] = []

    for chk in SURFACE_CHECKS:
        fp = repo / chk["file"]
        if not fp.is_file():
            missing_files.append(chk["file"])
            results.append({"id": chk["id"], "pillar": chk["pillar"], "passed": False, "reason": "missing_file"})
            continue

        raw = fp.read_text(encoding="utf-8")
        lang = chk["lang"]
        if lang == "json":
            doc = json.loads(raw)
            bad_threads = [
                k for k, v in doc.items()
                if not isinstance(v, dict) or v.get("default_action") == "allow"
            ]
            ok = len(doc) >= 4 and len(bad_threads) == 0
            results.append(
                {
                    "id": chk["id"],
                    "pillar": chk["pillar"],
                    "passed": ok,
                    "threads_checked": len(doc),
                    "reason": "ok" if ok else f"fail_open_threads:{bad_threads}",
                }
            )
            continue

        stripped = (
            strip_rust_comments_and_mask_literals(raw, mask_strings=False)
            if lang == "rust"
            else strip_c_comments_and_mask_literals(raw, mask_strings=False)
        )
        missing_subs = [s for s in chk["required_substrings"] if s not in stripped]
        ok = len(missing_subs) == 0
        results.append(
            {
                "id": chk["id"],
                "pillar": chk["pillar"],
                "passed": ok,
                "reason": "ok" if ok else f"missing_guard:{missing_subs}",
            }
        )

    passed_checks = sum(1 for r in results if r["passed"])
    unpatched = len(SURFACE_CHECKS) - passed_checks
    auto_embargo = unpatched > 0

    reintro_path = repo / "artifacts" / "rc_cve_reintro_receipt.json"
    mutants_verified = False
    if reintro_path.is_file():
        rdoc = json.loads(reintro_path.read_text(encoding="utf-8"))
        cases = rdoc.get("cases", [])
        mutants_verified = (
            len(cases) >= 4
            and all(c.get("verdict") == "PASS_BUG_CAUGHT" and c.get("passed") is True for c in cases)
            and rdoc.get("live_repo_unchanged") is True
        )

    return {
        "schema_version": "firecracker-live-audit-v1",
        "repo_root": repo.name,
        "checks_total": len(SURFACE_CHECKS),
        "checks_passed": passed_checks,
        "unpatched_findings": unpatched,
        "auto_embargo_latched": auto_embargo,
        "mutants_caught_verified": mutants_verified,
        "missing_files": missing_files,
        "passed": (unpatched == 0 and not auto_embargo),
        "checks": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Defensive live upstream audit for FirecrackerCodeCert.")
    parser.add_argument("--repo", default="", help="Repository root override.")
    parser.add_argument("--write", default="", help="Optional path to write live_audit_report.json.")
    ns = parser.parse_args(argv)

    repo = Path(ns.repo).resolve() if ns.repo else REPO_ROOT
    report = run_live_audit(repo)
    rendered = json.dumps(report, indent=2) + "\n"
    if ns.write:
        Path(ns.write).write_text(rendered, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(rendered)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
