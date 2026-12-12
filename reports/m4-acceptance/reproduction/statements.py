from pathlib import Path
import difflib
import hashlib
import importlib.util
import json
import re
import sys
import zipfile

base = Path(__file__).resolve().parent
old = base.parent / 'm1-acceptance/m0/CatalanIrrationalityLean'
new = base / 'fresh/CatalanIrrationalityLean'
ref = Path(sys.argv[1])
assert hashlib.sha256(ref.read_bytes()).hexdigest() == '24c5f16fa7d3fd6790df6602b52ee26d78933d4a7b7259a9e99f38bf55faa7a8'
print('M0 archive SHA-256:', hashlib.sha256(ref.read_bytes()).hexdigest())
with zipfile.ZipFile(ref) as archive:
    for key in archive.namelist():
        if key.endswith(('.lean', 'audit.py', 'locks.json', 'lean-toolchain', 'lake-manifest.json', 'lakefile.toml')):
            assert archive.read(key) == (old.parent / key).read_bytes(), key
print('All M0 .lean, audit.py, locks and Lake/Lean configuration bytes match previously clean-built baseline.')

def digest(data):
    return hashlib.sha256(data).hexdigest()

spec = importlib.util.spec_from_file_location('audit', new / 'scripts/audit.py')
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
locks = [json.loads((root / 'reports/locks.json').read_text()) for root in (old, new)]
maps = []
mains = []
for root, lock in zip((old, new), locks):
    files, sorries, bad, _ = audit.source_audit(root)
    hashes = audit.extract_theorem_hashes(root, files)
    blueprint = lock['blueprint_statements_sha256']
    public = lock['public_statements_sha256']
    assert len(blueprint) == 42 and len(public) == 4
    assert all(hashes[name] == value for name, value in blueprint.items())
    main_code = audit.lean_code((root / 'CatalanIrrationalityLean/Main.lean').read_text())
    for name, value in public.items():
        match = re.search(r'\btheorem\s+' + re.escape(name) + r'\s*:\s*(.*?)\s*:=', main_code, re.S)
        assert digest(''.join(match[1].split()).encode()) == value

    main = digest((root / 'CatalanIrrationalityLean/Main.lean').read_bytes())
    assert main == lock['main_sha256']
    print(root.parent.name, 'locks individually matched:', len(blueprint), len(public), 'Main.lean:', main)
    maps.append(blueprint | public)
    mains.append(main)
assert locks[1]['main_m0_sha256'] == mains[0] != mains[1]
assert sorries == {} and bad == []
assert maps[0].keys() == maps[1].keys()
delta = {name: {'m0_sha256': maps[0][name], 'm1_sha256': maps[1][name]}
         for name in maps[0] if maps[0][name] != maps[1][name]}
expected = {'CatalanIrrationality.N1_log_rat_enclosure_sound'}
assert set(delta) == expected
assert delta == {name: {k: v[k] for k in ('m0_sha256','m1_sha256')}
                 for name, v in locks[1]['statement_hash_diffs_from_M0'].items()}
m1 = base.parent / 'm1-acceptance/m1/CatalanIrrationalityLean'
m1_hashes = audit.extract_theorem_hashes(m1, audit.source_audit(m1)[0])
assert all(m1_hashes[name] == value for name, value in locks[1]['blueprint_statements_sha256'].items())
print('M1 accepted baseline: all 42 blueprint hashes match M4 actual source.')
print('Declared M1 exception:', json.dumps(delta, indent=2))
print('Full statement hash comparison:')
for name in sorted(maps[0]):
    print(name, maps[0][name], maps[1][name], 'same' if name not in delta else 'approved M1 change')
public = list(locks[1]['public_statements_sha256'])
targets = public + sorted(n for n in maps[1] if re.match(r'CatalanIrrationality\.T[123]_', n))
assert len(targets) == 7
(base / 'CompareTypes.lean').write_text(
    'import CatalanIrrationalityLean.Main\nset_option pp.fullNames true\n' +
    ''.join(f'#check {name}\n' for name in sorted(maps[0])))
(base / 'Audit.lean').write_text(
    'import CatalanIrrationalityLean.Main\n\n' +
    """example : Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 2) :=
  summable_inv_catalan_sq
example : Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 2) :=
  irrational_sum_inv_catalan_sq
example : Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 3) :=
  summable_inv_catalan_cube
example : Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 3) :=
  irrational_sum_inv_catalan_cube

""" + ''.join(f'#print axioms {name}\n' for name in targets))
(base / 'targets.txt').write_text('\n'.join(targets)+'\n')
for path in ('scripts/audit.py', 'CatalanIrrationalityLean/Main.lean'):
    print('\n' + ''.join(difflib.unified_diff(
        (old / path).read_text().splitlines(keepends=True),
        (new / path).read_text().splitlines(keepends=True), 'M0/' + path, 'M4/' + path)), end='')
print('\nProject set_option inventory:')
for p in files:
    for m in re.finditer(r'(?m)^\s*\bset_option[ \t]+([^\n]+)', audit.lean_code(p.read_text())):
        print(f'{p.relative_to(new)}:{p.read_text().count(chr(10), 0, m.end())+1}: {m[1].strip()}')
