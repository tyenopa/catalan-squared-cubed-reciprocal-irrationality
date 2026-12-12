from hashlib import sha256
from pathlib import Path
import re
import sys

out, compare = map(Path, sys.argv[1:])
names = [line.split()[1] for line in compare.read_text().splitlines() if line.startswith('#check ')]
assert len(names) == len(set(names)) == 46
types = []
pattern = re.compile(r'(?m)^(' + '|'.join(map(re.escape, names)) + r')(?=\s|\.\{|$)')
for side in ('M0', 'M4'):
    file = out / f'{side}_types.log'
    content = file.read_text()
    print(side, 'complete #check output SHA-256:', sha256(file.read_bytes()).hexdigest())
    matches = list(pattern.finditer(content))
    assert [m[1] for m in matches] == names and not re.search(r'(?m)^.*\berror:', content)
    types.append({m[1]: content[m.start():matches[i+1].start() if i+1 < len(matches) else len(content)]
                  for i, m in enumerate(matches)})
changes = [name for name in names if types[0][name] != types[1][name]]
assert changes == ['CatalanIrrationality.N1_log_rat_enclosure_sound'], changes
print('Type outputs unchanged:', len(names)-len(changes))
print('Type output changed in M1 (only):', *changes)
for side, declarations in zip(('M0', 'M4'), types):
    for name in changes:
        print(side, declarations[name], end='')
