import importlib.util
import json
import re
from hashlib import sha256
from pathlib import Path

base = Path(__file__).resolve().parent
out = base.parents[1] / 'outputs/m4-acceptance'
audit = json.loads((out/'audit.json').read_text())
cmd = (out/'audit-commands.log').read_text()
build = (out/'build.log').read_text(errors='backslashreplace')
assert 'Build completed successfully' in build
assert all(x in cmd for x in ('strict audit exit: 0', 'Independent Audit.lean compile exit: 0', 'M4 #check exit: 0'))
assert 'lake build exit: 0' in build
assert audit['mode'] == 'strict' and audit['axiom_query_exit_code'] == 0
assert audit['sorry_count'] == 0 and audit['sorry_dependent_declarations'] == [] and audit['errors'] == []
assert audit['main_matches_lock'] and not audit['main_unchanged_from_M0']
standard = {'propext', 'Classical.choice', 'Quot.sound'}
assert set(audit['axioms_seen']) == standard
policy = (out/'public-axioms.log').read_text()
entries = {n: {x.strip() for x in a.split(',')} for n, a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", policy)}
targets = (base/'targets.txt').read_text().splitlines()
assert len(targets) == 7 and set(entries) == set(targets)
assert all(entries[n] == standard == set(audit['declaration_axioms'][n]) for n in targets)
print('Independent print results matched strict audit for all seven targets.')
print('Independent Audit.olean SHA-256:', sha256((base/'IndependentAudit.olean').read_bytes()).hexdigest())

project = out/'project-axioms.log'
if project.exists():
    names = {}
    for line in project.read_text().splitlines():
        if line.startswith('DECL\t'):
            _, name, deps = line.split('\t')
            names[name] = {x.strip() for x in deps.strip('[]').split(',') if x.strip()}
    direct = audit['declaration_axioms']
    assert set(direct) <= set(names)
    assert all(names[n] == set(direct[n]) for n in direct)
    assert all(axioms <= standard for axioms in names.values())
    print('All individually audited declarations occur in the independent Lean inventory:', len(direct))
    extra = set(names) - set(direct)
    print('Additional declarations (including generated declarations):', len(extra))
    print('Additional private-name declarations:', sum(n.startswith('_private.') for n in extra))

    root = base/'fresh/CatalanIrrationalityLean'
    spec = importlib.util.spec_from_file_location('project_audit', root/'scripts/audit.py')
    audit_src = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit_src)
    explicit_private = set()
    for path in audit_src.source_audit(root)[0]:
        if path.name == 'Audit.lean':
            continue
        code = audit_src.lean_code(path.read_text())
        matches = re.findall(r"(?m)^\s*private\s+(?:(?:noncomputable|protected)\s+)*(?:theorem|lemma|def|abbrev|opaque)\s+([A-Za-z_][A-Za-z0-9_'.]*)", code)
        module = path.relative_to(root).with_suffix('').as_posix().replace('/', '.')
        prefix = 'CatalanIrrationality.' if re.search(r'\bnamespace\s+CatalanIrrationality\b', code) else ''
        for m in matches:
            explicit_private.add((module, prefix+m))
    private_names = {match.groups() for n in names if (match := re.match(r'^_private\.(.*?)\.\d+\.(.*)$', n))}
    assert explicit_private <= private_names, sorted(explicit_private-private_names)
    print('Explicit source private declarations individually covered:', len(explicit_private))
