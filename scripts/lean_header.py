#!/usr/bin/env python3
"""Minimal header check: copyright block must start at line 1."""
import sys
from pathlib import Path

COPY_START = "/-\nCopyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.\n"

def main():
    check = "--check" in sys.argv
    root = Path(".")
    bad = []
    for p in root.rglob("*.lean"):
        if ".lake" in p.parts or ".git" in p.parts:
            continue
        text = p.read_text(encoding="utf-8")
        if not text.startswith(COPY_START):
            bad.append(str(p))
    if bad:
        print("header drift:")
        for b in bad:
            print(f"  {b}")
        sys.exit(1)
    print("headers ok")

if __name__ == "__main__":
    main()
