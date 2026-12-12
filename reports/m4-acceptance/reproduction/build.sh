#!/bin/bash
set -euxo pipefail
root="$PWD"
out="$root/outputs/m4-acceptance"
base="$root/work/m4-acceptance"
dep="$root/work/m1-acceptance/m1/CatalanIrrationalityLean/.lake/packages"
archive=$(find "$HOME/Downloads" -name CatalanIrrationalityLean_M4_20261211.zip -print | head -1)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
mkdir "$base/fresh"
exec > "$out/build.log" 2>&1
printf '%s  %s\n' 533d1d2e4f6d47b299957cffc69d46a711b2aeec86daae4eb0b2995b7bcff7e9 "$archive" | shasum -a 256 -c -
unzip -q "$archive" -d "$base/fresh"
cd "$base/fresh/CatalanIrrationalityLean"
test ! -e .lake
test ! -e Audit.lean
test -z "$(find . -name '*.olean')"
lean --version
lake --version
shasum -a 256 lean-toolchain lake-manifest.json
python3 - "$dep" <<'PY'
import json, pathlib, subprocess, sys
for package in json.load(open("lake-manifest.json"))["packages"]:
    path = pathlib.Path(sys.argv[1]) / package["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()
    assert git("rev-parse", "HEAD") == package["rev"]
    assert git("remote", "get-url", "origin").rstrip("/") == package["url"].rstrip("/")
    assert not git("status", "--porcelain", "--untracked-files=no")
    print(package["name"], package["rev"], package["url"], "tracked source clean")
PY
mkdir .lake
ln -s "$dep" .lake/packages
set +e
python3 "$root/work/m2-m3a/measured.py" lake build
code=$?
printf 'lake build exit: %d\n' "$code"
exit "$code"
