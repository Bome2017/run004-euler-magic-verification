#!/usr/bin/env python3
"""Verify or intentionally regenerate MANIFEST.sha256 from tracked files."""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "MANIFEST.sha256"
LINE = re.compile(r"^([0-9a-f]{64})  (.+)$")


def tracked_files() -> list[str]:
    raw = subprocess.check_output(
        ["git", "-C", str(ROOT), "ls-files", "-z"],
    )
    paths = [p.decode("utf-8") for p in raw.split(b"\0") if p]
    return sorted(p for p in paths if p != "MANIFEST.sha256")


def digest(path: str) -> str:
    h = hashlib.sha256()
    with (ROOT / path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write_manifest(paths: list[str]) -> None:
    MANIFEST.write_text(
        "".join(f"{digest(path)}  {path}\n" for path in paths),
        encoding="utf-8",
    )
    print(f"wrote {MANIFEST.name}: {len(paths)} tracked files")


def verify(paths: list[str]) -> int:
    listed: dict[str, str] = {}
    errors: list[str] = []
    for number, raw in enumerate(MANIFEST.read_text(encoding="utf-8").splitlines(), 1):
        match = LINE.fullmatch(raw)
        if not match:
            errors.append(f"malformed manifest line {number}")
            continue
        expected, path = match.groups()
        if path in listed:
            errors.append(f"duplicate manifest path: {path}")
        listed[path] = expected

    if sorted(listed) != paths:
        errors.append("manifest paths do not exactly match tracked files")
        missing = sorted(set(paths) - set(listed))
        extra = sorted(set(listed) - set(paths))
        if missing:
            errors.append("missing: " + ", ".join(missing))
        if extra:
            errors.append("extra: " + ", ".join(extra))

    for path in sorted(set(paths) & set(listed)):
        actual = digest(path)
        if actual != listed[path]:
            errors.append(f"hash mismatch: {path}")

    if errors:
        for error in errors:
            print(f"MANIFEST ERROR: {error}", file=sys.stderr)
        return 1
    print(f"MANIFEST PASS: {len(paths)} tracked files, all hashes match")
    return 0


def main() -> int:
    paths = tracked_files()
    if sys.argv[1:] == ["--write"]:
        write_manifest(paths)
        return 0
    if sys.argv[1:]:
        print(f"usage: {Path(sys.argv[0]).name} [--write]", file=sys.stderr)
        return 2
    return verify(paths)


if __name__ == "__main__":
    raise SystemExit(main())
