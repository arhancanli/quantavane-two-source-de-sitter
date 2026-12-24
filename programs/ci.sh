#!/bin/bash
# usage: programs/ci.sh test | first PART PARTS | second PART PARTS | verdict RESULTS...
# Every job prints exactly one line that begins with RESULT and ends with exit code 1 if anything is open.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""; LAST=11.111111111112      # rho = 1/(m r_h)^2 <= 1/0.09, that is m r_h >= 0.3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
show() { sed -e 's/^RESULT/ended:/' "$1" | cut -c1-330 | tail -n "${LINES_SHOWN:-45}"; }
judge() { local title=$1 file=$2 code=$3 sec=$4; echo "    exit code $code, $sec s"; if [ "$code" -ne 0 ] || [ "$(grep -c '^RESULT' "$file")" -ne 1 ]; then open="$open; $title (exit code $code)"; fi; }
run() { # title, seconds, file for the output, command
  local title=$1 sec=$2 file=$3 t0=$SECONDS code; shift 3; echo "### $title"
  if [ -n "$DEADLINE" ] && [ $((DEADLINE - SECONDS)) -lt "$sec" ]; then sec=$((DEADLINE - SECONDS)); [ "$sec" -lt 1 ] && sec=1; fi
  timeout "$sec" "$@" > "$file" 2>&1; code=$?; show "$file"; judge "$title" "$file" "$code" $((SECONDS - t0)); }
start() { local sec=$1 file=$2; shift 2; rm -f "$file.code"; ( t0=$SECONDS; timeout "$sec" "$@" > "$file" 2>&1; echo "$? $((SECONDS - t0))" > "$file.code" ) & }      # in the background
collect() { local title=$1 file=$2 code sec; read -r code sec < "$file.code"; echo "### $title"; show "$file"; judge "$title" "$file" "$code" "$sec"; }
finish() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
compile() { c++ -O3 -ffp-contract=off -std=c++17 -o out/first programs/first.cpp 2> out/compile.txt || { tail -n 20 out/compile.txt; open="$open; compilation of first.cpp"; finish "$1"; }; }
case "$1" in
  test) # controls of both programs; five cells with both programs: r_h -> oo, p*, m r_h = 0.6, m r_h = 0.4 and the smallest radius, which is the hardest cell
    DEADLINE=2400                                    # seconds for the whole job; what is not finished then is reported as open
    compile test
    run "identities, exact" 300 out/identities.txt python3 programs/identities.py
    run "controls of the first program" 300 out/control1.txt out/first control
    export VB=1; n=0; : > out/five.txt
    for c in "0 0.05" "1.3 1.35" "2.75 2.8" "6.24 6.28" "11.1 11.12"; do n=$((n + 1)); run "first program, cell $c" 300 "out/c$n.txt" out/first cell $c; grep '^CELL' "out/c$n.txt" >> out/five.txt; done
    [ "$(wc -l < out/five.txt)" -ge 5 ] || open="$open; not all five cells were certified by the first program"
    start 1800 out/control2.txt python3 programs/second.py control
    for p in 0 1 2; do start 1800 "out/some$p.txt" python3 programs/second.py some out/five.txt "$p" 3; done; wait
    for p in 0 1 2; do collect "these cells with the second program, part $p of 3" "out/some$p.txt"; done
    collect "controls of the second program" out/control2.txt
    finish test ;;
  first)
    compile "first $2"; LINES_SHOWN=70 run "first program, part $2 of $3" 18000 "out/cells_$2.txt" out/first all "$2" "$3"
    finish "first $2" ;;
  second)
    cat cells/cells_*.txt 2> /dev/null | grep '^CELL' > out/cells.txt; echo "cells found: $(wc -l < out/cells.txt)"
    run "second program, part $2 of $3" 18000 "out/second_$2.txt" python3 programs/second.py cells out/cells.txt "$LAST" "$2" "$3"
    finish "second $2" ;;
  verdict)
    shift; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || open="$open; $r"; done; [ $# -eq 3 ] || open="$open; number of results"
    finish "certificate (C)" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
