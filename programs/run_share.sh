#!/bin/bash
# run_share.sh SHARE I N SECONDS : the parts k with k mod N = I of one share, on all cores, until the time is over. Prints one summary line; exit 1 if any part is open.
set -u; S=$1; I=$2; N=$3; END=$(( $(date +%s) + $4 )); mkdir -p lines
g++ -O3 -std=c++17 -w -ffp-contract=off -o charged_gb6 charged_gb6.cpp || { echo "RESULT LEFT $S: no program"; exit 1; }
P=$(./charged_gb6 parts "$S") || { echo "RESULT LEFT $S: unknown share"; exit 1; }
OUT="lines/${S}_${I}_of_${N}.txt"; W=$(seq "$I" "$N" $((P-1)) | wc -l)
seq "$I" "$N" $((P-1)) | xargs -P "$(nproc)" -I{} ./charged_gb6 part "$S" {} 1e12 "$END" > "$OUT"
K=$(grep "^CLOSED $S part " "$OUT" | awk '{print $4}' | sort -u | wc -l); grep -v '^CLOSED' "$OUT" | cut -c1-400 | head -15
B=$(awk '/^CLOSED/{for(i=1;i<NF;i++)if($i=="boxes")s+=$(i+1)}END{printf "%.0f",s}' "$OUT"); M=$(awk '/^CLOSED/{if($NF>m)m=$NF}END{printf "%d",m}' "$OUT")
if [ "$W" -gt 0 ] && [ "$K" -eq "$W" ]; then echo "RESULT CLOSED $S slice $I of $N: $K of $W parts (the share has $P), boxes $B, longest part $M s"; else echo "RESULT LEFT $S slice $I of $N: $K of $W parts closed, boxes $B"; exit 1; fi
