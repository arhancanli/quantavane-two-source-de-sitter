# Interval tests 84
A second program for the list of inequalities that `charged_gb6.cpp` tests on the branch interval-tests-74, with another method (Bernstein coefficients in one variable, centred forms in the other four), other formulas and outward rounding. These are tests: nothing is stated here beyond the printed lines.

- `programs/check2_12c.py test`: controls. The formulas are compared with `check_formula.py` (the file of the branch interval-tests-74), and two shares must stay open.
- `programs/check2_12c.py SHARE I N SECONDS`: slice I of N of one share. Every share has 256 parts.
- `programs/complete2.py DIR`: last job. Reads the output of all slices and prints RESULT COMPLETE only if each of the 256 parts of each of the 16 shares is closed exactly once.
