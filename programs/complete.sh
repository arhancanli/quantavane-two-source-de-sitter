#!/bin/bash
# complete.sh CONTROL SHARES : the last job. Complete only if the control job and every share job succeeded AND the CLOSED lines of all jobs contain every part of every share.
ok=1; [ "$1" = success ] || { echo "control job: $1"; ok=0; }; [ "$2" = success ] || { echo "share jobs: $2"; ok=0; }
cat all/*.txt > all_lines.txt 2>/dev/null || { echo "no lines"; ok=0; }
if grep -q '^LEFT' all_lines.txt; then echo "open parts: $(grep -c '^LEFT' all_lines.txt)"; ok=0; fi
python3 cover.py CLOSED all_lines.txt || ok=0
if [ $ok -eq 1 ]; then echo "RESULT COMPLETE: all shares closed"; else echo "RESULT NOT COMPLETE"; exit 1; fi
