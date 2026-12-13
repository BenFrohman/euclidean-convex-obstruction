#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Replay every project module with the Lean kernel checker (`leanchecker`, shipped with the toolchain).

The module list is built from every .lean file of the library: the root file EuclideanConvexObstruction.lean
and every file below EuclideanConvexObstruction/. There is no skip list. Any non-zero exit of the checker,
or a module that was not replayed, fails this script. Output goes to stdout (tee it into a log).
"""
import subprocess
import sys
from pathlib import Path

root = Path(".")
files = sorted(Path("EuclideanConvexObstruction").rglob("*.lean")) + [Path("EuclideanConvexObstruction.lean")]
mods = [".".join(f.with_suffix("").parts) for f in files]
if len(mods) < 6:
    print(f"FAIL: expected at least 6 modules, found {len(mods)}: {mods}")
    sys.exit(1)

failed = []
for m in mods:
    print(f"=== leanchecker {m}", flush=True)
    p = subprocess.run(["lake", "env", "leanchecker", m], capture_output=True, text=True)
    sys.stdout.write(p.stdout)
    sys.stdout.write(p.stderr)
    if p.returncode != 0:
        failed.append(m)
        print(f"[FAIL] {m} (exit {p.returncode})", flush=True)
    else:
        print(f"[OK] {m}", flush=True)
print(f"[SUMMARY] leanchecker replayed {len(mods) - len(failed)}/{len(mods)} modules")
if failed:
    print("LEANCHECKER FAILED: " + ", ".join(failed))
    sys.exit(1)
