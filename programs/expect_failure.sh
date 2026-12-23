#!/bin/bash
# Usage: ./expect_failure.sh command [arguments]
# For the controls: the command gets a wrong input and must refuse it. Succeeds only if the command ends with status 1, prints exactly one
# line that begins with RESULT, and this line begins with "RESULT NOT VERIFIED".
out=$(mktemp)
"$@" 2>&1 | tee "$out"
status=${PIPESTATUS[0]}
if [ "$status" -ne 1 ]; then echo "status $status, expected 1: the control was not rejected in the expected way"; exit 1; fi
if [ "$(grep -c '^RESULT' "$out")" -ne 1 ]; then echo "there is not exactly one RESULT line"; exit 1; fi
if ! grep -q '^RESULT NOT VERIFIED' "$out"; then echo "the control was not rejected"; exit 1; fi
echo "control rejected, as it must be"
