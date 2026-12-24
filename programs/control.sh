#!/bin/bash
# control.sh : tests of the programs. Prints one summary line at the end; exit 1 if anything is not as it should be.
F=0; no(){ echo "NOT AS IT SHOULD BE: $1"; F=1; }
g++ -O3 -std=c++17 -w -ffp-contract=off -o charged_gb6 charged_gb6.cpp || no "compiling"
./charged_gb6 round || no "outward rounding"
python3 check_formula.py 1 30 || no "formula against Theorem 11"
python3 far_bound.py || no "region x<=3/10"
for s in $(./charged_gb6 names); do ./charged_gb6 sample "$s" 60000 || no "interval arithmetic in $s"; done
END=$(( $(date +%s) + 600 ))
# must stay open: (1) sg=0 at the horizon of a neutral hole with J(r_h)=0, there the tested number is 0; (2) the first deformation at small nearly extremal holes, there it is negative
if ./charged_gb6 part control_neutral 0 2000000 $END; then no "control_neutral was closed"; fi
if ./charged_gb6 part control_corner 0 2000000 $END; then no "control_corner was closed"; fi
./charged_gb6 sample control_corner 400000 | tee corner.txt; awk '{for(i=1;i<NF;i++)if($i=="end"&&$(i+1)<0)k=1}END{exit !k}' corner.txt || no "no point with a negative value found in control_corner"
if ./charged_gb6 part a1_nearr2 0 10 $END; then no "a mistyped share was accepted"; fi
if ./charged_gb6 part a2_mid 0 3 $END; then no "a box limit of 3 was accepted as closed"; fi
if ./charged_gb6 part a2_mid 0 1e9 1 && ./charged_gb6 part a2_near2 5 1e9 1 && ./charged_gb6 part c1_near2 0 1e9 1; then no "a deadline in the past was accepted three times"; fi
# the grid: all parts together must pass, one part less must fail, the word CLOSED must fail
for s in $(./charged_gb6 names); do for ((k=0;k<$(./charged_gb6 parts "$s");k++)); do ./charged_gb6 box "$s" $k; done; done > boxes.txt
python3 cover.py BOX boxes.txt || no "the grid does not cover"
sed 1234d boxes.txt > less.txt; if python3 cover.py BOX less.txt; then no "a missing part was not noticed"; fi
if python3 cover.py CLOSED boxes.txt; then no "BOX lines were taken for CLOSED lines"; fi
if [ $F -eq 0 ]; then echo "RESULT CONTROL PASSED"; else echo "RESULT CONTROL FAILED"; exit 1; fi
