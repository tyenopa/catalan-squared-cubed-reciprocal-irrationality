#!/bin/bash
set -euxo pipefail
base="$PWD/work/m4-acceptance"
out="$PWD/outputs/m4-acceptance"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
export PATH="$bin:$PATH"
exec > "$out/nanoda-provenance.log" 2>&1
file "$bin/leanexport" "$bin/nanoda_bin"
shasum -a 256 "$bin/leanexport" "$bin/nanoda_bin"
lean --version
nanoda_bin --help | sed -n '1,6p'
leanexport Init -- sorryAx > "$base/disallowed.export.ndjson"
python3 - "$base" <<'PY'
from pathlib import Path
import json, sys
root = Path(sys.argv[1])
config = {
    'export_file_path': str(root/'disallowed.export.ndjson'),
    'use_stdin': False,
    'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'unpermitted_axiom_hard_error': True,
    'unsafe_permit_all_axioms': False,
    'nat_extension': True,
    'string_extension': True,
    'print_success_message': True,
}
(root/'disallowed.json').write_text(json.dumps(config, indent=2)+'\n')
PY
set +e
nanoda_bin "$base/disallowed.json"
code=$?
set -e
printf 'Negative control (sorryAx present) exit: %d\n' "$code"
test "$code" -ne 0
