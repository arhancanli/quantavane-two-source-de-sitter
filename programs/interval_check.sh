#!/usr/bin/env bash
# Theorem 5 for 5 <= p <= 100: from the certified values of g and g' to the whole interval, with two controls that must be refused.
# usage: interval_check.sh file_with_VALUE_lines ...
# One line that begins with RESULT. Exit code 1 if the certificate fails or if a control is not refused.
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); py=${PYTHON:-python3}
cat "$@" > "$t/all.txt"
$py -I "$here/sampling.py" 5 100 10 "$t/all.txt" > "$t/main.log"; a=$?
# control 1: half of the points (step 1/5). The window is then 9/5 on both sides, so the interval has to be a little shorter.
$py -I "$here/sampling.py" 26/5 499/5 5 "$t/all.txt" > "$t/c1.log"; b=$?
# control 2: the value g(50) with the wrong sign
awk '/^VALUE 50 /{$3=-$3} {print}' "$t/all.txt" > "$t/bad.txt"
$py -I "$here/sampling.py" 5 100 10 "$t/bad.txt" > "$t/c2.log"; c=$?
grep -v '^RESULT' "$t/main.log"
for k in 1 2; do echo "control $k answers: $(tail -1 "$t/c$k.log" | sed 's/^RESULT //')"; done
ok=1
[ $a -eq 0 ] && grep -qF 'RESULT equal labels: T(p,...,p) > 0 certified for all p in [5,100]' "$t/main.log" || { ok=0; echo "the certificate failed: $(tail -1 "$t/main.log" | sed 's/^RESULT //')"; }
[ $b -ne 0 ] && grep -qF 'T(p,...,p) > 0 NOT certified for all p in [26/5,499/5]' "$t/c1.log" || { ok=0; echo 'control 1 did not work'; }
[ $c -ne 0 ] && grep -qF 'T(p,...,p) > 0 NOT certified for all p in [5,100]' "$t/c2.log" || { ok=0; echo 'control 2 did not work'; }
cmp -s "$t/all.txt" "$t/bad.txt" && { ok=0; echo 'control 2 did not change a value'; }
if [ $ok -eq 1 ]; then echo "$(grep '^RESULT' "$t/main.log"); both controls refused"; exit 0; fi
echo 'RESULT equal labels [5,100]: FAILED'; exit 1
