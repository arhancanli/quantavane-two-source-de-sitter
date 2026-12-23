#!/bin/bash
# Runs everything on a 4-core machine; needs python 3.10 or newer, numpy, python-flint.   usage: bash run_all.sh
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
$PY -c 'import sys,numpy,flint; print("python",sys.version.split()[0],"numpy",numpy.__version__,"python-flint",flint.__version__)'
$PY -I second.py exact
for f in 1 2 3; do timeout 1200 $PY -I second.py $f none both 500 > main_$f.log 2>&1 & done; wait
for f in 1 2 3; do echo "=== family $f"; grep -v EXACT main_$f.log; done
for c in const family random; do
  for f in 1 2 3; do timeout 200 $PY -I second.py $f $c $([ $c = random ] && echo high || echo both) 60 > ctl_${c}_$f.log 2>&1 & done; wait
  for f in 1 2 3; do echo "=== control $c family $f"; grep -E 'halves|RESULT SECOND|Error' ctl_${c}_$f.log; done
done
echo "RESULT ALL DONE"
