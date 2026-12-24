#!/bin/sh
# usage: sh run_part.sh n index count [maxboxes]    one share of the certificate for dimension n+2. Exit code 1 if anything is open or a control fails.
set -u
n=$1; i=$2; c=$3; m=${4:-20000000}
c++ -O2 -ffp-contract=off -std=c++11 -o certify certify.cpp || exit 1
bad=0
if [ "$i" = 0 ]; then
  python3 check_identities.py | tail -1; [ "$(python3 check_identities.py | grep -c 'RESULT identities OK')" = 1 ] || bad=1
  for p in 0 5 4; do ./certify "$n" $p 1 || bad=1; done
  ./certify "$n" 3 "$m" || bad=1
fi
./certify "$n" 1 "$m" "$i" "$c" || bad=1
./certify "$n" 2 "$m" "$i" "$c" || bad=1
if [ $bad = 0 ]; then echo "RESULT n=$n share $i of $c: CLOSED"; else echo "RESULT n=$n share $i of $c: NOT CLOSED"; fi
exit $bad
