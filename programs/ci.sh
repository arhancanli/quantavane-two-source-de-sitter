#!/usr/bin/env bash
# usage: ci.sh PART ; PART = algebra | tube | upper | zone. Last line: RESULT part PART PASSED or FAILED, exit code 1 if anything is open.
cd "$(dirname "$0")"; fail=0; PY=${PY:-python3}; CXX=${CXX:-c++}; part=$1
must(){ name=$1; shift; echo "== $name"; "$@" > out_$part.txt 2>&1; c=$?; tail -n 45 out_$part.txt | cut -c1-260 | sed 's/^RESULT/  result:/'; if [ $c -ne 0 ] || ! grep -q "^RESULT.*PASSED" out_$part.txt; then echo "NOT PASSED: $name"; fail=1; fi; }
mustnot(){ name=$1; shift; echo "== control: $name"; "$@" > out_$part.txt 2>&1; c=$?; if [ $c -eq 1 ] && grep -q "^RESULT.*FAILED" out_$part.txt; then echo "rejected, right"; else echo "NOT REJECTED: $name"; tail -n 2 out_$part.txt | cut -c1-200; fail=1; fi; }
case $part in
algebra) must "identities, one solution" "$PY" check_id.py; must "identities, two solutions" "$PY" identities2.py; mustnot "wrong identity" "$PY" identities2.py control; must "exit near the horizon" "$PY" early.py;;
tube) must "tube and cone" "$PY" throat.py 1e-4 2e-4 0.018 0.03 20 16; must "order in the tube" "$PY" tube_order.py 16 48
  mustnot "tube too narrow" "$PY" throat.py 2e-5 4e-5 0.018 0.03 10 8; mustnot "cone too narrow" "$PY" throat.py 1e-4 2e-4 0.002 0.003 10 8;;
upper) "$PY" mkpoly.py && $CXX -O2 -std=c++17 -ffp-contract=off -o outer2 outer2.cpp || fail=1; must "outside, upper part" ./outer2 up;;
zone) "$PY" mkpoly.py && $CXX -O2 -std=c++17 -ffp-contract=off -o zone2 zone2.cpp || fail=1; must "outside, all q" ./zone2 .6430 .6466 20 4 20 24
  mustnot "c too large at the start" ./zone2 .6430 .6466 0 1 0 5 0.3 0.24; mustnot "window too small" ./zone2 .6445 .6450 4 0 4 14;;
*) echo "unknown part"; fail=1;;
esac
if [ $fail -eq 0 ]; then echo "RESULT part $part PASSED"; else echo "RESULT part $part FAILED"; fi
exit $fail
