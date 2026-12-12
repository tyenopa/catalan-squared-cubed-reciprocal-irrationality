#!/bin/bash
set -euxo pipefail
root="$PWD"
base="$root/work/m4-acceptance"
out="$root/outputs/m4-acceptance"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$base/fresh/CatalanIrrationalityLean"
while test ! -f .lake/build/lib/lean/CatalanIrrationalityLean.olean.hash; do
  if grep -q '^lake build exit: [1-9]' "$out/build.log"; then exit 1; fi
  sleep 4
done
set +e
lake env lean "$base/ProjectAxioms.lean" > "$out/project-axioms.log" 2>&1
probe_status=$?
set -e
printf 'Environment declaration probe exit: %d\n' "$probe_status"
test "$probe_status" -eq 0
cut -f 2 < <(grep $'^DECL\t' "$out/project-axioms.log") > "$base/export-roots.txt"
export_names=()
while IFS= read -r name; do export_names+=("$name"); done < "$base/export-roots.txt"
test "${#export_names[@]}" -gt 279
lake env leanexport CatalanIrrationalityLean -- "${export_names[@]}" \
  > "$base/m4.export.ndjson" 2> "$out/export.stderr.log"
shasum -a 256 "$base/m4.export.ndjson" > "$out/export.sha256"
wc -l -c "$base/m4.export.ndjson"
head -n 1 "$base/m4.export.ndjson"
python3 "$base/check-export.py" "$base/m4.export.ndjson" "$base/export-roots.txt" "$base/targets.txt" \
  > "$out/export-inventory.log"
python3 - "$base" "$out" <<'PY'
from pathlib import Path
import json, sys
base, out = map(Path, sys.argv[1:])
config = {
    'export_file_path': str(base/'m4.export.ndjson'),
    'use_stdin': False,
    'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'unpermitted_axiom_hard_error': True,
    'unsafe_permit_all_axioms': False,
    'nat_extension': True,
    'string_extension': True,
    'pp_declars': (base/'targets.txt').read_text().splitlines(),
    'pp_to_stdout': True,
    'print_success_message': True,
}
(out/'nanoda-config.json').write_text(json.dumps(config, indent=2)+'\n')
PY
set +e
python3 "$root/work/m2-m3a/measured.py" nanoda_bin "$out/nanoda-config.json" > "$out/nanoda.log" 2>&1
status=$?
set -e
printf 'nanoda exit: %d\n' "$status"
exit "$status"
