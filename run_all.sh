#!/bin/bash
# Complete run on a Linux machine: python3 with python-flint 0.9 and numpy, a C and a C++ compiler. PARTS = parallel jobs.
set -e
PARTS=${PARTS:-4}; PY=${PY:-python3}
mkdir -p log
cc -O2 -o norm norm.c; c++ -O2 -std=c++17 -o orbit orbit.cpp
$PY gen.py | tee log/gen.log
$PY cert_q.py | tee log/cert_q.log
$PY check_scaling.py | tee log/check_scaling.log
$PY prep.py | tee log/prep.log
./orbit 84 AB | tee log/orbit_AB.log
./orbit 84 BQ | tee log/orbit_BQ.log
$PY cert_end.py log/orbit_BQ.log | tee log/cert_end.log
./norm sys_inf.txt 290 ${KI:-70} inf.bin; $PY recon.py inf.bin 290 inf reduced | tee log/recon_inf.log
./norm sys_fin.txt 520 ${KF:-110} fin.bin; $PY recon.py fin.bin 520 fin reduced | tee log/recon_fin.log
$PY count.py | tee log/count.log
$PY lift.py | tee log/lift.log
for s in inf fin; do for ((i=0;i<PARTS;i++)); do $PY verify_elim.py $s $i $PARTS > log/verify_${s}_$i.log 2>&1 & done; wait; tail -qn1 log/verify_${s}_*.log; done
grep -L "^RESULT.*equality checked" log/verify_*.log | sed 's/^/NOT VERIFIED: /'
