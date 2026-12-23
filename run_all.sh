#!/bin/sh
set -e
P="${PYTHON:-python3}"
for f in check_einstein check_identities check_direct check_boundary check_charged_flat; do echo "== $f"; "$P" "$f.py"; done
for s in 1 2 3; do "$P" check_einstein.py $s; "$P" check_direct.py $s | tail -1; "$P" check_charged_flat.py $s; done
echo "ALL CHECKS PASSED"
