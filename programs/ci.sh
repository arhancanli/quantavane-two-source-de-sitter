#!/bin/bash
# usage: programs/ci.sh test | first PART | second PART | verdict RESULTS...
# Every job prints exactly one line that begins with RESULT and ends with exit code 1 if anything is open.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""
run() { # title, seconds, file for the output, command
  local title=$1 sec=$2 file=$3 t0=$SECONDS code; shift 3; echo "### $title"
  if [ -n "$DEADLINE" ] && [ $((DEADLINE - SECONDS)) -lt "$sec" ]; then sec=$((DEADLINE - SECONDS)); [ "$sec" -lt 1 ] && sec=1; fi
  timeout "$sec" "$@" > "$file" 2>&1; code=$?
  sed -e 's/^RESULT/ended:/' "$file" | cut -c1-260 | tail -n "${LINES_SHOWN:-45}"
  echo "    exit code $code, $((SECONDS - t0)) s"
  if [ "$code" -ne 0 ] || [ "$(grep -c '^RESULT' "$file")" -ne 1 ]; then open="$open; $title (exit code $code)"; fi
}
start() { local sec=$1 file=$2; shift 2; ( timeout "$sec" "$@" > "$file" 2>&1; echo $? > "$file.code" ) & }                  # in the background
collect() { local title=$1 file=$2 code; wait; code=$(cat "$file.code"); echo "### $title"; sed -e 's/^RESULT/ended:/' "$file" | cut -c1-260 | tail -n 45; echo "    exit code $code"
  if [ "$code" -ne 0 ] || [ "$(grep -c '^RESULT' "$file")" -ne 1 ]; then open="$open; $title (exit code $code)"; fi; }
finish() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
compile() { c++ -O3 -ffp-contract=off -std=c++17 -o out/first programs/first.cpp 2> out/compile.txt || { tail -n 20 out/compile.txt; open="$open; compilation of first.cpp"; finish "$1"; }; }
case "$1" in
  test) # controls of both programs and three cells: r_h -> oo, the crossing at p*, m r_h = 0.6
    DEADLINE=2400                                    # seconds for the whole job; what is not finished then is reported as open
    compile test
    run "identities, exact" 200 out/identities.txt python3 programs/identities.py
    run "controls of the first program" 300 out/control1.txt out/first control
    start 1200 out/control2.txt python3 programs/second.py control
    export VB=1
    run "cell 0 (r_h -> infinity)" 300 out/c1.txt out/first all 0 1
    run "cell 130 (contains p*)" 300 out/c2.txt out/first all 130 131
    run "cell 277 (m r_h = 0.6)" 1200 out/c3.txt out/first all 277 278
    cat out/c1.txt out/c2.txt out/c3.txt | grep '^CELL' > out/three.txt
    run "these cells with the second program" 2000 out/some.txt python3 programs/second.py some out/three.txt
    collect "controls of the second program" out/control2.txt
    finish test ;;
  first)
    compile "first $2"; a=$(($2 * 28)); b=$((a + 28)); [ "$b" -gt 278 ] && b=278
    LINES_SHOWN=60 run "cells $a to $b" 18000 "out/cells_$2.txt" out/first all "$a" "$b"
    finish "first $2" ;;
  second)
    cat cells/cells_*.txt 2> /dev/null | grep '^CELL' > out/cells.txt; echo "cells found: $(wc -l < out/cells.txt)"
    run "second program, part $2 of 10" 18000 "out/second_$2.txt" python3 programs/second.py cells out/cells.txt "$2" 10
    finish "second $2" ;;
  verdict)
    shift; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || open="$open; $r"; done
    finish "certificate (C)" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
