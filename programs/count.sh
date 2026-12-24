#!/bin/sh
# usage: DIR=directory NMIN=15 sh count.sh : the 13 expected shares must each be there once, for the same NMIN, and be CLOSED
bad=0; k=0
for s in "1 0 8" "1 1 8" "1 2 8" "1 3 8" "1 4 8" "1 5 8" "1 6 8" "1 7 8" "2 0 4" "2 1 4" "2 2 4" "2 3 4" "3 0 1"; do
  set -- $s
  l=$(cat "$DIR"/*.txt 2>/dev/null | grep "^RESULT all n >= $NMIN, chart $1 share $2 of $3: .* open 0 incomplete roots 0 gaps 0 cells [0-9]* CLOSED$" | wc -l)
  if [ "$l" -eq 1 ]; then k=$((k+1)); else echo "missing or open: chart $1 share $2 of $3"; bad=1; fi
done
r1=$(cat "$DIR"/*.txt | sed -n "s/^RESULT all n >= $NMIN, chart 1 .* roots \([0-9]*\) of .*/\1/p" | awk '{s+=$1} END {print s+0}')
r2=$(cat "$DIR"/*.txt | sed -n "s/^RESULT all n >= $NMIN, chart 2 .* roots \([0-9]*\) of .*/\1/p" | awk '{s+=$1} END {print s+0}')
r3=$(cat "$DIR"/*.txt | sed -n "s/^RESULT all n >= $NMIN, chart 3 .* roots \([0-9]*\) of .*/\1/p" | awk '{s+=$1} END {print s+0}')
[ "$r1" -eq 2080 ] && [ "$r2" -eq 8400 ] && [ "$r3" -eq 3840 ] || { echo "roots $r1 $r2 $r3"; bad=1; }
[ $bad -eq 0 ] && echo "RESULT all n >= $NMIN: COMPLETE, $k of 13 shares CLOSED, all $((r1+r2+r3)) root boxes" || echo "RESULT all n >= $NMIN: NOT COMPLETE, $k of 13 shares CLOSED"
exit $bad
