#!/bin/bash
# usage: programs/ci.sh zone KIND PART PARTS | test | verdict RESULTS... (needs the files of all jobs in the folder all). The last line begins with RESULT job; exit code 1 if anything is open.
cd "$(dirname "$0")" || exit 1
mkdir -p ../out; O=../out; open=""
build() { python3 mkpoly.py && c++ -O2 -ffp-contract=off -std=c++17 -o ../out/zone3 zone3.cpp 2> $O/compile.log || { tail -n 20 $O/compile.log; echo "RESULT job OPEN: compilation"; exit 1; }; }
run() { local title=$1 file=$2 t0=$SECONDS code; shift 2; echo "### $title"; timeout 3300 "$@" > "$O/$file" 2>&1; code=$?; grep -v '^P ' "$O/$file" | sed -e 's/^RESULT/ended:/' | cut -c1-260 | tail -n 60; echo "    exit code $code, $((SECONDS - t0)) s"
  if [ "$code" -ne 0 ] || [ "$(grep -c '^RESULT.*PASSED' "$O/$file")" -ne 1 ]; then open="$open; $title (exit code $code)"; fi; }
finish() { if [ -z "$open" ]; then echo "RESULT job $1 PASSED"; exit 0; fi; echo "RESULT job $1 OPEN: ${open#; }"; exit 1; }
case "$1" in
  zone) build; run "$2, part $3 of $4" "zone_$2_$3.txt" $O/zone3 "$2" "$3" "$4"; finish "$2 $3" ;;
  test) build; run "controls" t1.log $O/zone3 control; run "one solution" t2.log $O/zone3 point 0.6455; run "one solution, compared with own integration" t3.log python3 point.py $O/t2.log 0.6455
    run "the same with a changed equation" t4.log python3 point.py $O/t2.log 0.6455 control; grep -h '^RESULT' $O/t1.log $O/t2.log $O/t3.log $O/t4.log > $O/test.txt; finish test ;;
  verdict) shift; [ $# -eq 2 ] || open="$open; number of results"; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || open="$open; $r"; done
    run "controls of the comparison" c0.log python3 complete.py control; run "comparison of all cells" c1.log python3 complete.py ../all; finish "all parts" ;;
  *) echo "RESULT job unknown"; exit 1 ;;
esac
