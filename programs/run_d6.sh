#!/bin/bash
# run_d6.sh NAME PAR REG a0 a1 aparts p0 p1 pparts om0 om1 CORNER X0   : all parts on all cores; one RESULT line; exit 1 if any part is not CLOSED
set -u; N=$1; PAR=$2; REG=$3; A0=$4; A1=$5; NA=$6; P0=$7; P1=$8; NP=$9; W0=${10}; W1=${11}; C=${12}; X0=${13}
g++ -O2 -std=c++17 -w -ffp-contract=off -o charged_d6 charged_d6.cpp || exit 1; rm -f "out_$N"_*
python3 - "$@" <<'PY' > "jobs_$N"
import sys; from fractions import Fraction as F
N,PAR,REG,A0,A1,NA,P0,P1,NP,W0,W1,C,X0=sys.argv[1:]; NA,NP=int(NA),int(NP); p=lambda i:F(P0)+(F(P1)-F(P0))*i/NP
fl=lambda q:'%.17g'%float(q)
for i in range(NP):
    for j in range(NA): print(PAR,REG,A0,A1,fl(p(i)),fl(p(i+1)),W0,W1,'2e8',j,NA,0,2,C,X0)
PY
T=$(wc -l < "jobs_$N"); xargs -P "$(nproc)" -L 1 ./charged_d6 < "jobs_$N" > "out_$N" 2>&1; K=$(grep -c '^CLOSED' "out_$N"); grep -v '^CLOSED' "out_$N" | head -20
B=$(awk '/^CLOSED/{for(i=1;i<=NF;i++)if($i=="boxes")s+=$(i+1)}END{printf "%.0f",s}' "out_$N"); echo "$N: closed $K of $T parts, boxes $B"
if [ "$K" -eq "$T" ]; then echo "RESULT ALL CHECKS PASSED $N"; else echo "LEFT $((T-K)) parts of $N"; exit 1; fi
