#!/bin/bash
set -euxo pipefail
root="$PWD"
base="$root/work/m4-acceptance"
out="$root/outputs/m4-acceptance"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$base/fresh/CatalanIrrationalityLean"
while test ! -f .lake/build/lib/lean/CatalanIrrationalityLean/Main.olean.hash; do
  if grep -q '^lake build exit: [1-9]' "$out/build.log"; then exit 1; fi
  sleep 4
done
set +e
python3 scripts/audit.py --strict --output-dir reports/independent > "$out/strict-audit.log" 2>&1
code=$?
set -e
printf 'strict audit exit: %d\n' "$code"
cp reports/independent/{audit.json,axioms.log} "$out/"
mv Audit.lean "$base/ScriptGeneratedAudit.lean"
cp "$base/Audit.lean" Audit.lean
cp Audit.lean "$out/Audit.lean"
set +e
lake env lean -o "$base/IndependentAudit.olean" Audit.lean > "$out/public-axioms.log" 2>&1
example_status=$?
lake env lean "$base/CompareTypes.lean" > "$out/M4_types.log" 2>&1
types_status=$?
set -e
printf 'Independent Audit.lean compile exit: %d\nM4 #check exit: %d\n' "$example_status" "$types_status"
test "$code" -eq 0 && test "$example_status" -eq 0 && test "$types_status" -eq 0
