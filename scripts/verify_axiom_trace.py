#!/usr/bin/env python3
"""Fail closed unless the axiom log covers the exact trace and expected union."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TRACE_SOURCE = ROOT / "src" / "AxiomTrace.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRINT = re.compile(r"^#print axioms ([A-Za-z0-9_.'-]+)$", re.MULTILINE)
WITH_AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^]]*)\]")
WITHOUT_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {Path(sys.argv[0]).name} AXIOM_LOG", file=sys.stderr)
        return 2

    expected = PRINT.findall(TRACE_SOURCE.read_text(encoding="utf-8"))
    text = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
    reports: dict[str, set[str]] = {}
    duplicates: list[str] = []

    for name, raw_axioms in WITH_AXIOMS.findall(text):
        axioms = {part.strip() for part in raw_axioms.split(",") if part.strip()}
        if name in reports:
            duplicates.append(name)
        reports[name] = axioms
    for name in WITHOUT_AXIOMS.findall(text):
        if name in reports:
            duplicates.append(name)
        reports[name] = set()

    errors: list[str] = []
    if duplicates:
        errors.append("duplicate reports: " + ", ".join(sorted(set(duplicates))))
    if set(reports) != set(expected):
        missing = sorted(set(expected) - set(reports))
        extra = sorted(set(reports) - set(expected))
        if missing:
            errors.append("missing reports: " + ", ".join(missing))
        if extra:
            errors.append("unexpected reports: " + ", ".join(extra))
    if len(expected) != len(set(expected)):
        errors.append("duplicate #print axioms declarations in AxiomTrace.lean")
    if "sorryAx" in text:
        errors.append("sorryAx appears in the axiom log")
    if re.search(r"(^|\n).*error:", text, re.IGNORECASE):
        errors.append("Lean reported an error while elaborating the trace")

    used = set().union(*reports.values()) if reports else set()
    if used != ALLOWED:
        errors.append(
            "axiom union mismatch: expected "
            + ", ".join(sorted(ALLOWED))
            + "; found "
            + ", ".join(sorted(used))
        )

    if errors:
        for error in errors:
            print(f"AXIOM TRACE ERROR: {error}", file=sys.stderr)
        return 1

    print(f"AXIOM TRACE PASS: {len(expected)} declarations")
    print("AXIOMS FOUND: " + ", ".join(sorted(used)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
