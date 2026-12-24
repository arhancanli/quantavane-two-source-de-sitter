# Interval tests 84, one share in a second form
Branch interval-tests-84, run 51627349463, was very slow for the share `c1_mid` (its parts with small z0 and z1). There the number F is about 0.005 and was computed as a difference of numbers of size 2, so the intervals were wide unless the boxes were very small. The tested numbers are positive there and not small compared with F squared.

- `programs/check2_12c.py`: the same program with a second form of the two numbers f and F, used for `c1_mid` only. The two forms are equal as formulas: `python3 programs/check2_12c.py test programs/check_formula.py` compares them at random points, with 90 digits and with each other, and runs a false inequality that must stay open.
- `programs/old/check2_12c_1.py` is the file of run 51627349463, `programs/old/check2_12c_2.py` the file of branch interval-tests-84b (share `a3_near2`).
- `programs/same_path_1.py`, `programs/same_path_2.py`: apply the listed changes to the older file and compare byte for byte with the newer one.
- The last job takes the output files of the earlier runs for the other 15 shares and the new file for `c1_mid`, and runs `programs/complete2.py`. Only the line RESULT COMPLETE counts.
