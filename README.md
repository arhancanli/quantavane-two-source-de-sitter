# Interval tests 84, repetition of one share
Branch interval-tests-84, run 51627349463, left 13 of the 256 parts of the share `a3_near2` open: the search divided the wrong variable and stopped at boxes of width 1e-11. The tested numbers were positive there.

- `programs/check2_12c.py`: the same program with a second rule for dividing the variable p, used for `a3_near2` only. `programs/old/check2_12c.py` is the file of that run.
- `programs/same_path.py OLD NEW`: undoes the two changed statements and compares byte for byte.
- The last job takes the output files of run 51627349463 for the other 15 shares and the new file for `a3_near2`, and runs `programs/complete2.py`. Only the line RESULT COMPLETE counts.
