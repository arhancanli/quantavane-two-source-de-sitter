#!/bin/sh
# usage: run_second.sh i m n1 n2 : second program, all n with n1 <= n <= n2 and n mod m = i. Exit code 1 if one of them is not closed.
c++ -O2 -std=c++11 -frounding-math -ffp-contract=off -o coverB coverB.cpp || exit 1
bad=0; n=$3
while [ $n -le $4 ]; do
  if [ $((n % $2)) -eq $1 ]; then ./coverB $n test && ./coverB $n control && ./coverB $n cover 0 1 || bad=1; fi
  n=$((n+1))
done
[ $bad -eq 0 ] && echo "RESULT share $1 of $2, second program, n = $3 to $4: CLOSED" || echo "RESULT share $1 of $2, second program, n = $3 to $4: NOT CLOSED"
exit $bad
