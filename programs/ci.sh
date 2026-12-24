#!/bin/bash
# usage: programs/ci.sh test | first PART PARTS | second PART PARTS | verdict RESULTS... (needs the files of all jobs in the folder all)
# Every job prints exactly one line that begins with RESULT and ends with exit code 1 if anything is open.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""; RANGE=11.1111111111:25      # range of rho
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 BATCH=120
show() { sed -e 's/^RESULT/ended:/' "$1" | cut -c1-330 | tail -n "${LINES_SHOWN:-45}"; }
judge() { local title=$1 file=$2 code=$3 sec=$4; echo "    exit code $code, $sec s"; if [ "$code" -ne 0 ] || [ "$(grep -c '^RESULT' "$file")" -ne 1 ]; then open="$open; $title (exit code $code)"; fi; }
run() { # title, seconds, file for the output, command
  local title=$1 sec=$2 file=$3 t0=$SECONDS code; shift 3; echo "### $title"
  if [ -n "$DEADLINE" ] && [ $((DEADLINE - SECONDS)) -lt "$sec" ]; then sec=$((DEADLINE - SECONDS)); [ "$sec" -lt 1 ] && sec=1; fi
  timeout "$sec" "$@" > "$file" 2>&1; code=$?; show "$file"; judge "$title" "$file" "$code" $((SECONDS - t0)); }
start() { local sec=$1 file=$2; shift 2; rm -f "$file.code"; ( t0=$SECONDS; timeout "$sec" "$@" > "$file" 2>&1; echo "$? $((SECONDS - t0))" > "$file.code" ) & }      # in the background
collect() { local title=$1 file=$2 code sec; read -r code sec < "$file.code"; echo "### $title"; show "$file"; judge "$title" "$file" "$code" "$sec"; }
finish() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
case "$(uname -m)" in x86_64) ARCH="-march=x86-64-v3";; *) ARCH="";; esac                 # fused multiply-add as one instruction; without it the same result, only slower
compile() { c++ -O3 -ffp-contract=off $ARCH -std=c++17 -o out/first programs/first.cpp 2> out/compile.txt || { tail -n 20 out/compile.txt; open="$open; compilation of first.cpp"; finish "$1"; }; }
case "$1" in
  test) # controls of both programs; six cells with both programs; the last one is the hardest
    DEADLINE=6600                                    # seconds for the whole job; what is not finished then is reported as open
    compile test
    run "identities, exact" 300 out/identities.txt python3 programs/identities.py
    run "controls of the first program" 900 out/control1.txt out/first control
    c++ -O3 -ffp-contract=off $ARCH -std=c++17 -o out/arithmetic programs/arithmetic.cpp 2> out/compile2.txt && out/arithmetic > out/random.txt || open="$open; compilation of arithmetic.cpp"
    run "arithmetic of both programs against exact rational numbers" 300 out/arithmetic.txt python3 programs/arithmetic.py out/random.txt
    export VB=1; n=0; : > out/six.txt
    for c in "14 14.01" "16 16.01" "18 18.01" "20 20.01" "22 22.01" "24.99 25"; do n=$((n + 1)); run "first program, cell $c" 900 "out/c$n.txt" out/first cell $c; grep '^CELL' "out/c$n.txt" >> out/six.txt; done
    [ "$(wc -l < out/six.txt)" -ge 6 ] || open="$open; not all six cells were certified by the first program"
    cp out/first programs/first; cp out/six.txt programs/strips.txt      # the strips and boxes of these cells are compared with a reference solution of 60 digits
    run "enclosures of the first program against the reference solution" 1500 out/containment1.txt python3 programs/containment.py first
    start 3000 out/containment2.txt python3 programs/containment.py second
    start 1800 out/control2.txt python3 programs/second.py control; wait
    collect "enclosures of the second program against the reference solution" out/containment2.txt
    collect "controls of the second program" out/control2.txt
    for p in 0 1 2; do start 3600 "out/some$p.txt" python3 programs/second.py some out/six.txt "$p" 3; done; wait      # three at the same time, as in the job second
    for p in 0 1 2; do collect "these cells with the second program, part $p of 3" "out/some$p.txt"; done
    finish test ;;
  first)
    compile "first $2"; LINES_SHOWN=70 run "first program, part $2 of $3" 16500 "out/cells_$2.txt" out/first all "$2" "$3"
    finish "first $2" ;;
  second)
    cat cells/cells_*.txt 2> /dev/null | grep '^CELL' > out/cells.txt; echo "cells found: $(wc -l < out/cells.txt)"
    for p in "$2" $(($2 + $3)) $(($2 + 2 * $3)); do start 16500 "out/second_$p.txt" python3 programs/second.py cells out/cells.txt "$RANGE" "$p" $((3 * $3)); done; wait      # three parts at the same time
    for p in "$2" $(($2 + $3)) $(($2 + 2 * $3)); do collect "second program, part $p of $((3 * $3))" "out/second_$p.txt"; done
    finish "second $2" ;;
  verdict)
    shift; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || open="$open; $r"; done; [ $# -eq 3 ] || open="$open; number of results"
    run "controls of the comparison" 60 out/complete0.txt python3 programs/complete.py control; run "comparison of the lists of cells" 60 out/complete.txt python3 programs/complete.py all
    finish "all parts" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
