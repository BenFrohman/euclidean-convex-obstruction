#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Fail if any tracked .lean file uses sorry, admit, native_decide, sorryAx, or declares an axiom.

Comments (line and nested block/doc), string literals, and character literals are
blanked before scanning, so mentions such as "no sorryAx" in a doc comment do not
count. Run from the repository root: python3 scripts/check_banned.py
"""
import re
import subprocess
import sys

BLOCK_OPEN = "/" + "-"
BLOCK_CLOSE = "-" + "/"


def blank(s: str) -> str:
    return "".join(ch if ch == "\n" else " " for ch in s)


def strip(src: str) -> str:
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(src[i:j]))
            i = j
        elif src.startswith(BLOCK_OPEN, i):
            depth, j = 0, i
            while j < n:
                if src.startswith(BLOCK_OPEN, j):
                    depth += 1
                    j += 2
                elif src.startswith(BLOCK_CLOSE, j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            out.append(blank(src[i:j]))
            i = j
        elif c == "r" and re.match(r'r#*"', src[i:]):
            m = re.match(r'r(#*)"', src[i:])
            term = '"' + m.group(1)
            j = src.find(term, i + m.end())
            j = n if j < 0 else j + len(term)
            out.append(blank(src[i:j]))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                if src[j] == "\n":
                    break
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(blank(src[i:j]))
            i = j
        elif c == "'" and re.match(r"'(?:\\.|[^'\\\n])'", src[i:]):
            m = re.match(r"'(?:\\.|[^'\\\n])'", src[i:])
            out.append(" " * m.end())
            i += m.end()
        else:
            out.append(c)
            i += 1
    return "".join(out)


BANNED = [
    (re.compile(r"\b(sorry|admit|native_decide|sorryAx)\b"), "banned tactic/constant"),
    (re.compile(r"\baxiom\s+[A-Za-z_\u00C0-\uFFFF]"), "axiom declaration"),
]


def main() -> int:
    files = subprocess.run(["git", "ls-files", "*.lean"], check=True,
                           capture_output=True, text=True).stdout.split()
    if not files:
        print("[FAIL] no .lean files found")
        return 1
    bad = 0
    for f in files:
        code = strip(open(f, encoding="utf-8").read())
        for lineno, line in enumerate(code.splitlines(), 1):
            for pat, why in BANNED:
                m = pat.search(line)
                if m:
                    bad += 1
                    print(f"[FAIL] {f}:{lineno}: {why}: {m.group(0).strip()}")
    if bad:
        print(f"[FAIL] {bad} banned occurrence(s) in {len(files)} .lean files")
        return 1
    print(f"[PASS] {len(files)} .lean files scanned (comments/strings ignored): "
          "no sorry, admit, native_decide, sorryAx, or axiom declarations")
    return 0


if __name__ == "__main__":
    sys.exit(main())
