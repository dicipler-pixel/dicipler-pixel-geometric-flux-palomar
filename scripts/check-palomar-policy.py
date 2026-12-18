#!/usr/bin/env python3
"""Independent local Palomar policy + metadata sync check for this package."""
from pathlib import Path
import json, os, re, sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
failures = []

def code_only(text: str) -> str:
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
        elif text[i] == "'" and i + 3 < n and text[i+1] == '\\' and text[i+3] == "'":
            i += 4
        elif text[i] == "'" and i + 2 < n and text[i+2] == "'":
            i += 3
        else:
            out.append(text[i]); i += 1
    return ''.join(out)

lean_texts = {}
for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
    rel = Path(dirpath).relative_to(ROOT)
    if rel.parts and rel.parts[0] in {'.git', '.lake'}:
        dirnames[:] = []
        continue
    if rel == Path('.'):
        dirnames[:] = [d for d in dirnames if d not in {'.git', '.lake'}]
    for d in list(dirnames):
        p = Path(dirpath) / d
        if p.is_symlink():
            failures.append(f"{p.relative_to(ROOT)}: symlinked directory in repository")
            dirnames.remove(d)
    for name in sorted(filenames):
        p = Path(dirpath) / name
        relp = p.relative_to(ROOT)
        if p.is_symlink():
            failures.append(f"{relp}: symbolic link")
            continue
        if p.suffix == '.lean':
            data = p.read_bytes()
            try:
                text = data.decode('utf-8')
            except UnicodeDecodeError:
                failures.append(f"{relp}: not valid UTF-8")
                continue
            lean_texts[str(relp)] = text
            if re.search(r'Apache[- ]2\.0|Apache License', text, re.I):
                failures.append(f"{relp}: contains Apache license text in MIT repository")
            lines = text.splitlines()
            if not lines or lines[0] != 'module':
                failures.append(f"{relp}: line 1 is not exactly `module`")
            if len(lines) > 10000:
                failures.append(f"{relp}: {len(lines)} lines > 10000")
            stripped = code_only(text)
            if re.search(r'\bs!"', text):
                failures.append(f"{relp}: interpolated string literal is not allowed")
            if relp == Path('Challenge.lean'):
                if len(lines) > 300:
                    failures.append(f"Challenge.lean: {len(lines)} lines > 300 target")
                if len(lines) > 1000 or len(data) > 102400:
                    failures.append("Challenge.lean: exceeds hard 1000-line/100KiB cap")
                for m in re.finditer(r'\b(?:public\s+)?import\s+([A-Za-z0-9_.]+)', stripped):
                    mod = m.group(1)
                    if not (mod == 'Mathlib' or mod.startswith('Mathlib.')):
                        failures.append(f"Challenge.lean: non-Mathlib import {mod!r}")
                for tok in ['native_decide', 'set_option', 'maxHeartbeats', 'sorryAx']:
                    if re.search(rf'\b{re.escape(tok)}\b', stripped):
                        failures.append(f"Challenge.lean: forbidden token {tok}")
                if re.search(r'\baxiom\b', stripped):
                    failures.append("Challenge.lean: axiom declaration")
            else:
                for tok in ['sorry', 'admit', 'native_decide', 'set_option', 'maxHeartbeats', 'sorryAx']:
                    if re.search(rf'\b{re.escape(tok)}\b', stripped):
                        failures.append(f"{relp}: forbidden token {tok}")
                if re.search(r'\baxiom\b', stripped):
                    failures.append(f"{relp}: axiom declaration")

# Metadata & sync checks
comp_path = ROOT / "comparator.json"
yaml_path = ROOT / "formalization.yaml"
lic_path = ROOT / "LICENSE"
readme_path = ROOT / "README.md"

for req in ("Challenge.lean", "Solution.lean", "README.md", "PROVENANCE.md"):
    if not (ROOT / req).exists():
        failures.append(f"{req}: missing")
if not lic_path.exists():
    failures.append("LICENSE: missing")
if not comp_path.exists():
    failures.append("comparator.json: missing")
if not yaml_path.exists():
    failures.append("formalization.yaml: missing")

if comp_path.exists() and yaml_path.exists():
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    comp_theorems = comp.get("theorem_names", [])
    comp_defs = comp.get("definition_names", [])
    comp_axioms = set(comp.get("permitted_axioms", []))

    if not comp_theorems:
        failures.append("comparator.json: empty theorem_names")
    if comp.get("enable_nanoda") is not True:
        failures.append("comparator.json: enable_nanoda is not true")
    if len(comp_theorems) != len(set(comp_theorems)):
        failures.append("comparator.json: duplicate entries in theorem_names")
    if len(comp_defs) != len(set(comp_defs)):
        failures.append("comparator.json: duplicate entries in definition_names")
    if not comp_axioms.issubset(STANDARD_AXIOMS):
        failures.append(f"comparator.json: non-standard permitted_axioms {sorted(comp_axioms - STANDARD_AXIOMS)}")

    yaml_text = yaml_path.read_text(encoding="utf-8")
    # Check project.license vs LICENSE
    m_lic = re.search(r'^project:\n(?:[ \t].*\n)*?  license:\s*"?([A-Za-z0-9.\-]+)"?', yaml_text, re.M)
    if not m_lic:
        failures.append("formalization.yaml: missing project.license")
    elif lic_path.exists():
        lic_id = m_lic.group(1)
        lic_body = lic_path.read_text(encoding="utf-8")
        if lic_id != "MIT":
            failures.append(f"LICENSE: project.license is {lic_id!r}, expected MIT")
        elif "MIT License" not in lic_body:
            failures.append("LICENSE: does not match project.license MIT")

    # Check status.axioms and status.main_results declarations
    m_status_ax = re.search(r'^  axioms:\s*\[([^\]]*)\]', yaml_text, re.M)
    if not m_status_ax:
        failures.append("formalization.yaml: missing status.axioms")
    else:
        status_axioms = set(re.findall(r'"([^"]+)"', m_status_ax.group(1)))
        if status_axioms != comp_axioms:
            failures.append(f"formalization.yaml: status.axioms {sorted(status_axioms)} != comparator.json permitted_axioms {sorted(comp_axioms)}")

    try:
        import yaml as _yaml
    except Exception:
        _yaml = None
    if _yaml is not None:
        try:
            ydata = _yaml.safe_load(yaml_text)
            mrs = ydata.get('status', {}).get('main_results', [])
            if not isinstance(mrs, list) or not mrs:
                failures.append("formalization.yaml: status.main_results is missing or empty")
            else:
                for ent in mrs:
                    if ent.get('declaration') not in comp_theorems:
                        failures.append(f"formalization.yaml: main_results entry {ent.get('declaration')!r} not in comparator.json")
                    if ent.get('sorry_count') != 0:
                        failures.append(f"formalization.yaml: {ent.get('declaration')} sorry_count != 0")
                    if set(ent.get('axioms', [])) - STANDARD_AXIOMS:
                        failures.append(f"formalization.yaml: {ent.get('declaration')} has non-standard axioms")
            al = ydata.get('alignment', {}).get('statements', [])
            al_names = [e.get('lean') for e in al] if isinstance(al, list) else []
            if set(al_names) != set(comp_theorems):
                failures.append("formalization.yaml: alignment.statements does not match comparator.json theorem names")
        except Exception as exc:
            failures.append(f"formalization.yaml: parse error {exc}")

    yaml_decls = re.findall(r'^\s*-\s*declaration:\s*"([^"]+)"', yaml_text, re.M)
    if len(yaml_decls) != len(set(yaml_decls)):
        failures.append("formalization.yaml: duplicate declarations in status.main_results")
    if set(yaml_decls) != set(comp_theorems):
        only_comp = sorted(set(comp_theorems) - set(yaml_decls))
        only_yaml = sorted(set(yaml_decls) - set(comp_theorems))
        failures.append(f"comparator.json <-> formalization.yaml theorem mismatch: only_in_comparator={only_comp}, only_in_yaml={only_yaml}")

    # Check every comparator theorem/def exists in both Challenge.lean and Solution.lean
    for fname in ("Challenge.lean", "Solution.lean"):
        if fname in lean_texts:
            stripped = code_only(lean_texts[fname])
            for full_name in comp_theorems + comp_defs:
                short = full_name.rsplit(".", 1)[-1]
                if not re.search(rf'\b(?:theorem|lemma|def|noncomputable\s+def|abbrev)\s+{re.escape(short)}\b', stripped):
                    failures.append(f"{fname}: missing declaration `{short}` listed in comparator.json")

# Library import-graph rules: root aggregator covers every module transitively;
# no library module imports the root.
def module_name_of(relp: str) -> str:
    return relp[:-5].replace('/', '.')

pkg_modules = {module_name_of(str(p.relative_to(ROOT))): p for p in (ROOT / 'GeometricFlux').rglob('*.lean')}
if 'GeometricFlux.lean' in lean_texts and pkg_modules:
    graph = {}
    for mn, p in pkg_modules.items():
        body = code_only(p.read_text(encoding='utf-8'))
        graph[mn] = re.findall(r'\b(?:public\s+)?import\s+([A-Za-z0-9_.]+)', body)
        if 'GeometricFlux' in graph[mn]:
            failures.append(f"{p.relative_to(ROOT)}: imports the library root GeometricFlux")
    root_imports = re.findall(r'\b(?:public\s+)?import\s+([A-Za-z0-9_.]+)', code_only(lean_texts['GeometricFlux.lean']))
    seen = set()
    stack = list(root_imports)
    while stack:
        m = stack.pop()
        if m in seen: continue
        seen.add(m)
        stack.extend(graph.get(m, []))
    for mn, p in sorted(pkg_modules.items()):
        if mn not in seen:
            failures.append(f"GeometricFlux.lean: root aggregator does not import {mn} (directly or transitively)")

if readme_path.exists():
    rtext = readme_path.read_text(encoding="utf-8")
    if re.search(r"notability criterion|research-interest/notability", rtext, re.I):
        failures.append("README.md: contains Palomar rubric meta-talk (notability criterion)")

if failures:
    print("\n".join(failures))
    sys.exit(1)
print("PASS: all .lean policy, license, comparator/formalization sync, and README checks passed")
