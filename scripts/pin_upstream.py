#!/usr/bin/env python3
"""Programmatic 3-upstream & ConstellationCore v3.0.0 SHA-256 pinner for FirecrackerCodeCert."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any

EXPECTED_CORE_SHA = "0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e"
EXPECTED_CORE_BYTES = 1186139

UPSTREAM_SPECS: tuple[dict[str, Any], ...] = (
    {
        "name": "vm-memory",
        "dir": "third_party/vm-memory",
        "repo_url": "https://github.com/rust-vmm/vm-memory",
        "commit_sha": "4837300812be77e9071b3cf0abeaa6c8390a6431",
        "crate_version": "0.18.0",
        "license": "Apache-2.0 OR BSD-3-Clause",
        "files": [
            "Cargo.toml",
            "src/lib.rs",
            "src/address.rs",
            "src/guest_memory.rs",
            "src/region.rs",
            "src/mmap/mod.rs",
            "src/mmap/windows.rs",
            "src/mmap/unix.rs",
        ],
    },
    {
        "name": "vm-virtio",
        "dir": "third_party/vm-virtio",
        "repo_url": "https://github.com/rust-vmm/vm-virtio",
        "commit_sha": "87bf424736548126983c278b0d49a7b061e38b12",
        "crate_version": "virtio-queue 0.18.0",
        "license": "Apache-2.0 AND BSD-3-Clause",
        "files": [
            "Cargo.toml",
            "virtio-queue/Cargo.toml",
            "virtio-queue/src/lib.rs",
            "virtio-queue/src/defs.rs",
            "virtio-queue/src/chain.rs",
            "virtio-queue/src/queue.rs",
            "virtio-queue/src/desc/split.rs",
        ],
    },
    {
        "name": "firecracker",
        "dir": "third_party/firecracker",
        "repo_url": "https://github.com/firecracker-microvm/firecracker",
        "commit_sha": "4c4355622379786165d92128ee3c452cc8362fd1",
        "crate_version": "vmm 0.1.0",
        "license": "Apache-2.0",
        "files": [
            "Cargo.toml",
            "src/vmm/Cargo.toml",
            "src/vmm/src/rate_limiter/mod.rs",
            "src/vmm/src/seccomp.rs",
            "src/seccompiler/Cargo.toml",
            "src/seccompiler/src/lib.rs",
            "src/seccompiler/src/types.rs",
            "resources/seccomp/x86_64-unknown-linux-musl.json",
        ],
    },
)


def lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def build_pins(root: Path) -> tuple[dict[str, Any], dict[str, Any]]:
    repos_out: list[dict[str, Any]] = []
    flat_files: list[str] = []
    flat_sha: dict[str, str] = {}

    for spec in UPSTREAM_SPECS:
        up_dir = root / spec["dir"]
        if not up_dir.is_dir():
            raise FileNotFoundError(f"Missing read-only upstream checkout: {up_dir}")
        head_sha = subprocess.check_output(
            ["git", "-C", str(up_dir), "rev-parse", "HEAD"], text=True
        ).strip()
        if head_sha != spec["commit_sha"]:
            raise ValueError(
                f"{spec['name']} commit SHA mismatch: got {head_sha}, expected {spec['commit_sha']}"
            )
        per_repo_sha: dict[str, str] = {}
        for rel in spec["files"]:
            fp = up_dir / rel
            if not fp.is_file():
                raise FileNotFoundError(f"Expected upstream file missing: {fp}")
            dig = lf_sha256(fp)
            per_repo_sha[rel] = dig
            scoped = f"{spec['name']}/{rel}"
            flat_files.append(scoped)
            flat_sha[scoped] = dig

        repos_out.append(
            {
                "name": spec["name"],
                "upstream_repo": spec["repo_url"],
                "commit_sha": head_sha,
                "crate_version": spec["crate_version"],
                "license": spec["license"],
                "files": list(spec["files"]),
                "file_sha256": per_repo_sha,
            }
        )

    upstream_pin: dict[str, Any] = {
        "schema_version": "1.0.0",
        "upstreams": repos_out,
        "files": flat_files,
        "file_sha256": flat_sha,
    }

    vendor_path = root / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    if not vendor_path.is_file():
        raise FileNotFoundError(f"Missing vendored ConstellationCoreSingle.lean: {vendor_path}")
    vendor_bytes = vendor_path.read_bytes().replace(b"\r\n", b"\n")
    core_sha = hashlib.sha256(vendor_bytes).hexdigest()
    if core_sha != EXPECTED_CORE_SHA or len(vendor_bytes) != EXPECTED_CORE_BYTES:
        raise ValueError(
            f"ConstellationCoreSingle.lean mismatch: bytes={len(vendor_bytes)} sha={core_sha}"
        )

    core_pin: dict[str, Any] = {
        "schema_version": "1.0.0",
        "canon_name": "ConstellationCore",
        "canon_version": "3.0.0",
        "concept_doi": "10.5281/zenodo.25448872",
        "vendored_path": "lean/Vendor/ConstellationCoreSingle.lean",
        "sha256": core_sha,
        "bytes": len(vendor_bytes),
        "excluded_from_tier1": True,
    }
    return upstream_pin, core_pin


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pin or verify FirecrackerCodeCert upstreams & canon.")
    parser.add_argument("--verify", action="store_true", help="Verify written pin JSONs match disk.")
    ns = parser.parse_args(argv)

    root = Path(__file__).resolve().parent.parent
    art = root / "artifacts"
    art.mkdir(parents=True, exist_ok=True)
    up_path = art / "upstream_pin.json"
    core_path = art / "constellation_core_pin.json"

    upstream_pin, core_pin = build_pins(root)
    if ns.verify:
        disk_up = json.loads(up_path.read_text(encoding="utf-8"))
        disk_core = json.loads(core_path.read_text(encoding="utf-8"))
        assert disk_up == upstream_pin, "upstream_pin.json drift detected!"
        assert disk_core == core_pin, "constellation_core_pin.json drift detected!"
        print(
            json.dumps(
                {
                    "verified": True,
                    "upstreams": {r["name"]: r["commit_sha"] for r in upstream_pin["upstreams"]},
                    "pinned_files": len(upstream_pin["files"]),
                    "core_sha": core_pin["sha256"],
                },
                indent=2,
            )
        )
        return 0

    up_path.write_text(json.dumps(upstream_pin, indent=2) + "\n", encoding="utf-8", newline="\n")
    core_path.write_text(json.dumps(core_pin, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        json.dumps(
            {
                "written": True,
                "upstreams": {r["name"]: r["commit_sha"] for r in upstream_pin["upstreams"]},
                "pinned_files": len(upstream_pin["files"]),
                "core_sha": core_pin["sha256"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
