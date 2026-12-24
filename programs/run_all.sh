#!/bin/sh
# usage: run_all.sh c i m : chart c, share i of m, for all n >= NMIN (environment variable, default 98). One RESULT line; exit code 1 if anything is open.
c++ -std=c++11 -O2 -frounding-math -ffp-contract=off -o allD allD.cpp || exit 1
./allD cover "$1" "$2" "$3" | tee out_$1_$2_$3.txt
grep -q "CLOSED$" out_$1_$2_$3.txt && ! grep -q "NOT CLOSED" out_$1_$2_$3.txt
