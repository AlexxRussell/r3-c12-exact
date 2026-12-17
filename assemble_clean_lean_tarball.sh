#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B lean/verify_c1.py --sources-only
python3 -B - <<'PY'
"""Package only manifest-listed proof sources, the verifier and the audit receipts."""
from pathlib import Path
import gzip
import hashlib
import tarfile

base = Path("lean")
sources = [base / line.split("  ")[1] for line in (base / "SOURCES_SHA256.txt").read_text().splitlines()]
files = sources + [
    base / name
    for name in ["KERNEL_AUDIT_RECEIPT.txt", "PP_ALL_TRANSCRIPT.txt", "SOURCES_SHA256.txt", "verify_c1.py"]
]
files.extend([Path("README.md"), Path("LICENSE-CODE.txt")])
archive = Path("r3-c12-exact-lean-v1.0.0.tar.gz")
with archive.open("xb") as output, gzip.GzipFile(
    filename="", mode="wb", fileobj=output, compresslevel=5, mtime=0
) as data:
    with tarfile.open(fileobj=data, mode="w|", format=tarfile.USTAR_FORMAT) as tar:
        for f in sorted(files):
            if f.is_symlink() or not f.is_file():
                raise SystemExit(f"Invalid input: {f}")
            info = tarfile.TarInfo("r3-c12-exact/" + f.as_posix())
            info.size = f.stat().st_size
            with f.open("rb") as src:
                tar.addfile(info, src)
print(hashlib.sha256(archive.read_bytes()).hexdigest(), archive.name)
PY
