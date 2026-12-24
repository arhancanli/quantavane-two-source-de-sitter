#!/bin/bash
# usage: programs/ci.sh test | cell N | verdict RESULTS... | join
# Every job prints exactly one line that begins with RESULT and ends with exit code 1 if anything is open.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 BATCH=120
show() { sed -e 's/^RESULT/ended:/' "$1" | cut -c1-330 | tail -n 45; }
run() { # title, seconds, file for the output, command
  local title=$1 sec=$2 file=$3 t0=$SECONDS code; shift 3; echo "### $title"
  timeout "$sec" "$@" > "$file" 2>&1; code=$?; show "$file"; echo "    exit code $code, $((SECONDS - t0)) s"
  if [ "$code" -ne 0 ] || [ "$(grep -c '^RESULT' "$file")" -ne 1 ]; then open="$open; $title (exit code $code)"; fi; }
finish() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
case "$(uname -m)" in x86_64) ARCH="-march=x86-64-v3";; *) ARCH="";; esac                 # fused multiply-add as one instruction; without it the same result, only slower
compile() { c++ -O3 -ffp-contract=off $ARCH -std=c++17 "$@" 2> out/compile.txt || { tail -n 20 out/compile.txt; open="$open; compilation"; }; }
case "$1" in
  test)
    run "the programs are those of 86b, except for one number" 60 out/same.txt python3 programs/same.py
    run "controls of the comparison" 120 out/join0.txt python3 programs/complete_all.py control
    run "identities, exact" 300 out/identities.txt python3 programs/identities.py
    compile -o out/first programs/first.cpp; run "controls of the first program" 600 out/control1.txt out/first control
    compile -o out/arithmetic programs/arithmetic.cpp; out/arithmetic > out/random.txt || open="$open; random elements"
    run "arithmetic of both programs against exact rational numbers" 300 out/arithmetic.txt python3 programs/arithmetic.py out/random.txt
    run "controls of the second program" 900 out/control2.txt python3 programs/second.py control
    echo "### control: with the old limit 12 a box of the cell 24.07 24.08 stays undecided, as in 86b"          # stopped at the first such box
    compile -DDEPTH=12 -o out/first12 programs/first.cpp; timeout 600 out/first12 cell 24.07 24.08 2>&1 | grep -m 1 'UNDECIDED' > out/old.txt; cat out/old.txt
    grep -q 'UNDECIDED rho \[24.07000000,24.08000000\] v \[-1.89' out/old.txt && echo "    as it must be" || open="$open; the old limit did not reproduce the open box"
    finish test ;;
  cell) # one base cell [N/100, (N+1)/100] with both programs
    N=$2; [[ "$N" =~ ^[0-9]{4}$ ]] || { echo "RESULT cell OPEN: number"; exit 1; }
    a="${N:0:2}.${N:2:2}"; M=$((N + 1)); b="${M:0:2}.${M:2:2}"; compile -o out/first programs/first.cpp
    run "first program, base cell $a $b" 1500 "out/first_$N.txt" out/first cell "$a" "$b"
    grep '^CELL' "out/first_$N.txt" > out/pieces.txt
    run "second program, base cell $a $b" 1700 "out/second_$N.txt" python3 programs/second.py cells out/pieces.txt "$a:$b"
    finish "base cell $a $b" ;;
  verdict)
    shift; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || open="$open; $r"; done; [ $# -eq 3 ] || open="$open; number of results"
    run "the base cells of cells.txt with both programs" 60 out/some.txt python3 programs/complete_all.py some all87 cells.txt
    finish "base cells $(tr '\n' ' ' < cells.txt | sed 's/ *$//')" ;;
  join) # the files of the run 86b are in all86, those of this run in all87
    run "controls of the comparison" 120 out/join0.txt python3 programs/complete_all.py control
    run "0.2 <= m r_h <= 0.3 with both programs, runs 86b and 87 together" 60 out/join.txt python3 programs/complete_all.py join all86 all87 cells.txt
    finish "0.2 <= m r_h <= 0.3, runs 86b and 87 together" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
