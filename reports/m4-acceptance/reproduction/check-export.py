import json
from pathlib import Path
import sys

export, roots_file, targets_file = map(Path, sys.argv[1:])
roots = set(roots_file.read_text().splitlines())
targets = set(targets_file.read_text().splitlines())
names = {0: ''}
declarations = set()
axioms = set()

def record(info):
    declarations.add(names[info['name']])

with export.open() as source:
    for lines, line in enumerate(source, 1):
        obj = json.loads(line)
        if 'in' in obj:
            piece = obj['str'] if 'str' in obj else obj['num']
            prefix = names[piece['pre']]
            label = str(piece['str'] if 'str' in piece else piece['i'])
            names[obj['in']] = prefix + '.' + label if prefix else label
        elif 'axiom' in obj:
            record(obj['axiom'])
            axioms.add(names[obj['axiom']['name']])
        elif 'inductive' in obj:
            for field in ('types', 'ctors', 'recs'):
                for info in obj['inductive'][field]:
                    record(info)
        elif 'quot' in obj:
            record(obj['quot'])
        else:
            for tag in ('opaque', 'def', 'thm'):
                if tag in obj:
                    record(obj[tag])
                    break

print('Export rows:', lines)
print('Unique declaration names:', len(declarations))
print('Requested project roots:', len(roots))
print('Private-name project roots:', sum(name.startswith('_private.') for name in roots))
print('Independent export axiom inventory:', sorted(axioms))
print('Roots missing:', sorted(roots-declarations))
print('Public and T1–T3 present:', sorted(targets&declarations))
mathlib_witnesses = {'catalan', 'Irrational', 'Real.log'}
print('Mathlib dependency witnesses present:', sorted(mathlib_witnesses & declarations))
assert mathlib_witnesses <= declarations
assert roots <= declarations and targets <= roots
assert axioms == {'propext', 'Classical.choice', 'Quot.sound'}
