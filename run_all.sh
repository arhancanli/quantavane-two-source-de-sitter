#!/bin/sh
set -e
cd "$(dirname "$0")"
for seed in 11 12 13; do python3 check_exact.py $seed | tail -1; done
python3 check_static.py small | tail -1
if [ "$1" = full ]; then python3 check_static.py full 600 0.06; python3 check_static.py full 1200 0.03; fi
