#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Check the log of `lake env lean PrintAxioms.lean` against the standard axioms.

Usage: check_print_axioms.py PRINT_AXIOMS_LOG [VERIFY_AXIOMS_LOG]

Every theorem line must be "'T' depends on axioms: [...]" with only propext,
Classical.choice, Quot.sound, or "'T' does not depend on any axioms". If the
VerifyAxioms log is given, the two audits must cover exactly the same theorems.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    text = open(sys.argv[1], encoding="utf-8").read()
    # Lean wraps long axiom lists onto indented continuation lines; rejoin them.
    text = re.sub(r"\n(?=[ \t])", "", text)
    seen = {}
    bad = 0
    for line in text.splitlines():
        if not line.strip():
            continue
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line)
        if m:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            seen[m.group(1)] = sorted(axs)
            extra = axs - ALLOWED
            if extra:
                bad += 1
                print(f"[FAIL] {m.group(1)} depends on non-standard axioms: {sorted(extra)}")
            continue
        m = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m:
            seen[m.group(1)] = []
            continue
        bad += 1
        print(f"[FAIL] unexpected output line: {line}")
    if "sorryAx" in text:
        bad += 1
        print("[FAIL] sorryAx appears in the output")
    if not seen:
        print("[FAIL] no #print axioms results found")
        return 1
    if len(sys.argv) > 2:
        v = set(re.findall(r"^\[PASS\] (\S+) ->", open(sys.argv[2], encoding="utf-8").read(), re.M))
        if v != set(seen):
            bad += 1
            print(f"[FAIL] theorem sets differ: only in VerifyAxioms {sorted(v - set(seen))}; "
                  f"only in PrintAxioms {sorted(set(seen) - v)}")
    if bad:
        return 1
    print(f"[PASS] #print axioms: {len(seen)} theorems, only propext, Classical.choice, Quot.sound "
          "(or no axioms); no sorry; theorem set matches VerifyAxioms.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
