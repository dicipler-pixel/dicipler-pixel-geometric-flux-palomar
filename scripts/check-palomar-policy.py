#!/usr/bin/env python3
"""Independent local Palomar policy check for this package."""
from pathlib import Path
import os, re, sys

ROOT = Path(__file__).resolve().parents[1]
failures = []

def code_only(text: str) -> str:
    # remove nested /- -/ comments, -- line comments, and string literals
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                i += 1
        elif in_str:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                in_str = False; out.append(' '); i += 1
            else:
                i += 1
        elif text.startswith('/-', i):
            depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text[i] == '"':
            in_str = True; i += 1
        else:
            out.append(text[i]); i += 1
    return ''.join(out)

for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
    rel = Path(dirpath).relative_to(ROOT)
    if rel.parts and rel.parts[0] in {'.git', '.lake'}:
        dirnames[:] = []
        continue
    # reject symlinked directories inside the repository (except .lake/packages)
    if rel == Path('.'):
        dirnames[:] = [d for d in dirnames if d not in {'.git', '.lake'}]
    for d in list(dirnames):
        p = Path(dirpath) / d
        if p.is_symlink():
            failures.append(f"{p.relative_to(ROOT)}: symlinked directory in repository")
            dirnames.remove(d)
    for name in sorted(filenames):
        p = Path(dirpath) / name
        if p.suffix != '.lean':
            continue
        relp = p.relative_to(ROOT)
        if p.is_symlink():
            failures.append(f"{relp}: symbolic link")
            continue
        data = p.read_bytes()
        try:
            text = data.decode('utf-8')
        except UnicodeDecodeError:
            failures.append(f"{relp}: not valid UTF-8")
            continue
        lines = text.splitlines()
        if not lines or lines[0] != 'module':
            failures.append(f"{relp}: line 1 is not exactly `module`")
        if len(lines) > 10000:
            failures.append(f"{relp}: {len(lines)} lines > 10000")
        if relp == Path('Challenge.lean'):
            if len(lines) > 300:
                failures.append(f"Challenge.lean: {len(lines)} lines > 300 target")
            if len(lines) > 1000 or len(data) > 102400:
                failures.append(f"Challenge.lean: exceeds hard 1000-line/100KiB cap")
            for lineno, line in enumerate(lines, 1):
                s = line.strip()
                if s.startswith(('import ', 'public import ')):
                    mod = s.split('import', 1)[1].strip()
                    if mod.startswith(('GeometricFlux', 'Challenge', 'Solution')):
                        failures.append(f"Challenge.lean:{lineno}: non-Mathlib import {mod!r}")
            stripped = code_only(text)
            for tok in ['native_decide', 'set_option', 'maxHeartbeats']:
                if re.search(rf'\b{re.escape(tok)}\b', stripped):
                    failures.append(f"Challenge.lean: forbidden token {tok}")
            if re.search(r'^\s*axiom\b', stripped, re.M):
                failures.append("Challenge.lean: axiom declaration")
        else:
            stripped = code_only(text)
            for tok in ['sorry', 'admit', 'native_decide', 'set_option', 'maxHeartbeats']:
                if re.search(rf'\b{re.escape(tok)}\b', stripped):
                    failures.append(f"{relp}: forbidden token {tok}")
            if re.search(r'^\s*axiom\b', stripped, re.M):
                failures.append(f"{relp}: axiom declaration")

if failures:
    print("\n".join(failures))
    sys.exit(1)
print(f"PASS: all .lean files pass line-1 module, size, symlink and forbidden-token checks")
