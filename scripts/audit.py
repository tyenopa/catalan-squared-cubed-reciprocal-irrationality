#!/usr/bin/env python3
"""Audit all project Lean sources and kernel axiom dependencies for CatalanIrrationalityLean.
Default: intermediate milestones permit explicit sorryAx; --strict: final zero-sorry policy.
"""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'.lake', '.git', '.lean-runtime'}
FORBIDDEN = ('axiom', 'admit', 'native_decide', 'unsafe', 'implemented_by', 'extern')
INVENTORY = ('instance', 'notation', 'macro', 'macro_rules', 'elab', 'elab_rules', 'syntax')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

PUBLIC_THEOREMS = [
    (
        'summable_inv_catalan_sq',
        'Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 2)',
    ),
    (
        'irrational_sum_inv_catalan_sq',
        "Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 2)",
    ),
    (
        'summable_inv_catalan_cube',
        'Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 3)',
    ),
    (
        'irrational_sum_inv_catalan_cube',
        "Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 3)",
    ),
]


def lean_code(s):
    """Mask nested comments and strings, preserving offsets and line numbers."""
    a = list(s)
    i = 0
    depth = 0

    def mask(k):
        if a[k] != '\n':
            a[k] = ' '

    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                mask(i); mask(i + 1); depth += 1; i += 2
            elif s.startswith('-/', i):
                mask(i); mask(i + 1); depth -= 1; i += 2
            else:
                mask(i); i += 1
        elif s.startswith('/-', i):
            mask(i); mask(i + 1); depth = 1; i += 2
        elif s.startswith('--', i):
            while i < len(s) and s[i] != '\n':
                mask(i); i += 1
        elif s[i] == '"':
            mask(i); i += 1
            while i < len(s):
                if s[i] == '\\':
                    mask(i); i += 1
                    if i < len(s):
                        mask(i); i += 1
                elif s[i] == '"':
                    mask(i); i += 1; break
                else:
                    mask(i); i += 1
        else:
            i += 1
    return ''.join(a)


def source_audit(root):
    counts = {}
    bad = []
    inventory = []
    files = sorted(
        p for p in root.rglob('*.lean')
        if not EXCLUDED.intersection(p.relative_to(root).parts)
    )
    for p in files:
        raw = p.read_text()
        c = lean_code(raw)
        rel = str(p.relative_to(root))
        n = len(re.findall(r'\bsorry\b', c))
        if n:
            counts[rel] = n
        for tok in FORBIDDEN:
            for m in re.finditer(r'\b' + tok + r'\b', c):
                bad.append(f'{rel}:{c.count(chr(10), 0, m.start()) + 1}: forbidden {tok}')
        for m in re.finditer(r'\bset_option\s+debug\s*\.\s*skipKernelTC\b', c):
            bad.append(f'{rel}:{c.count(chr(10), 0, m.start()) + 1}: forbidden set_option debug.skipKernelTC')
        lines = raw.splitlines()
        for m in re.finditer(r'\b(' + '|'.join(INVENTORY) + r')\b', c):
            ln = c.count('\n', 0, m.start()) + 1
            inventory.append({
                'file': rel,
                'line': ln,
                'kind': m.group(1),
                'source': lines[ln - 1].strip(),
            })
    return files, counts, bad, inventory


def extract_theorem_hashes(root, files):
    """Return dict mapping full declaration name -> sha256 of whitespace-normalized statement."""
    hashes = {}
    for p in files:
        if p.name == 'Audit.lean':
            continue
        c = lean_code(p.read_text())
        ns = 'CatalanIrrationality.' if re.search(r'\bnamespace\s+CatalanIrrationality\b', c) else ''
        for m in re.finditer(
            r'(?m)^\s*(?:(?:noncomputable|private|protected|public)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\'.]*)\b(.*?)\s*:=',
            c,
            re.S,
        ):
            name = ns + m.group(1)
            sig = ''.join(m.group(2).split())
            hashes[name] = hashlib.sha256(sig.encode()).hexdigest()
    return hashes


def parse_axioms(log):
    result = {}
    for name, entry in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log, re.S):
        result[name] = sorted({x.strip() for x in entry.split(',') if x.strip()})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        result[name] = []
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--strict', action='store_true')
    parser.add_argument('--source-only', action='store_true', help='lexical audit only; not an axiom audit')
    parser.add_argument('--output-dir', default='reports/m0')
    args = parser.parse_args()
    root = ROOT
    out = root / args.output_dir
    out.mkdir(parents=True, exist_ok=True)
    files, counts, bad, inventory = source_audit(root)

    mainfile = root / 'CatalanIrrationalityLean/Main.lean'
    code = lean_code(mainfile.read_text())
    if re.search(r'\b(?:def|abbrev|opaque|instance|variable|notation|macro|elab|syntax)\b', code):
        bad.append('Main contains a custom definition, ambient variable or syntax declaration')

    lock = json.loads((root / 'reports/locks.json').read_text())
    digest = hashlib.sha256(mainfile.read_bytes()).hexdigest()

    public_hashes = {}
    for thm_name, _ in PUBLIC_THEOREMS:
        m = re.search(r'\btheorem\s+' + re.escape(thm_name) + r'\s*:\s*(.*?)\s*:=', code, re.S)
        h = hashlib.sha256(''.join(m.group(1).split()).encode()).hexdigest() if m else None
        public_hashes[thm_name] = h
        if h != lock['public_statements_sha256'].get(thm_name):
            bad.append(f'Locked public theorem statement changed ({thm_name}); Claude confirmation is required')

    all_stmt_hashes = extract_theorem_hashes(root, files)
    for name, expected_h in lock.get('blueprint_statements_sha256', {}).items():
        if all_stmt_hashes.get(name) != expected_h:
            bad.append(f'Locked blueprint statement changed ({name})')

    found = []
    query_code = None
    declaration_axioms = {}
    if not args.source_only:
        queries = []
        for p in files:
            if p.name == 'Audit.lean':
                continue
            c = lean_code(p.read_text())
            ns = 'CatalanIrrationality.' if re.search(r'\bnamespace\s+CatalanIrrationality\b', c) else ''
            queries.extend(
                ns + m.group(1)
                for m in re.finditer(
                    r'(?m)^\s*(?:(?:noncomputable|protected|public)\s+)*(?:theorem|lemma|def|abbrev|opaque)\s+([A-Za-z_][A-Za-z0-9_\'.]*)',
                    c,
                )
            )
        audit_source = root / 'Audit.lean'
        examples = ''.join(
            f'example : {typ} := {name}\n' for name, typ in PUBLIC_THEOREMS
        )
        audit_source.write_text(
            'import CatalanIrrationalityLean.Main\n'
            + examples
            + ''.join('#print axioms ' + name + '\n' for name in queries)
        )
        proc = subprocess.run(
            ['lake', 'env', 'lean', 'Audit.lean'],
            cwd=root,
            text=True,
            capture_output=True,
        )
        query_code = proc.returncode
        log = proc.stdout + proc.stderr
        (out / 'axioms.log').write_text(log)
        print(log, end='')
        if proc.returncode:
            bad.append('Lean axiom query failed')
        declaration_axioms = parse_axioms(log)
        missing = set(queries) - set(declaration_axioms)
        if missing:
            bad.append('Missing axiom query results: ' + ', '.join(sorted(missing)))
        for name, axioms in declaration_axioms.items():
            names = set(axioms)
            found.extend(names)
            extra = names - ALLOWED_AXIOMS - ({'sorryAx'} if not args.strict else set())
            if extra:
                bad.append(name + ': unexpected axioms: ' + ', '.join(sorted(extra)))
        if not declaration_axioms:
            bad.append('No axiom output parsed')

    if args.strict and sum(counts.values()):
        bad.append('Strict final audit rejects remaining placeholders')

    report = {
        'mode': 'strict' if args.strict else f"{lock.get('milestone', 'M0')} / intermediate milestone",
        'source_only': args.source_only,
        'source_files': len(files),
        'sorry_count': sum(counts.values()),
        'sorry_by_file': counts,
        'declaration_inventory': inventory,
        'main_sha256': digest,
        'main_unchanged_from_M0': digest == lock.get('main_m0_sha256', lock['main_sha256']),
        'main_matches_lock': digest == lock['main_sha256'],
        'public_statements_sha256': public_hashes,
        'audited_declarations_count': len(declaration_axioms),
        'axioms_seen': sorted(set(found)),
        'declaration_axioms': declaration_axioms,
        'sorry_dependent_declarations': [n for n, a in declaration_axioms.items() if 'sorryAx' in a],
        'axiom_query_exit_code': query_code,
        'errors': bad,
    }
    (out / 'audit.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
    (out / 'declarations.md').write_text(
        '# プロジェクト内のinstance・notation・macro・elab・syntax宣言\n\n'
        + (
            '該当宣言なし。\n'
            if not inventory
            else '\n'.join(
                f"- `{d['file']}:{d['line']}` [{d['kind']}] `{d['source']}`"
                for d in inventory
            ) + '\n'
        )
    )
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return bool(bad)


if __name__ == '__main__':
    sys.exit(main())
