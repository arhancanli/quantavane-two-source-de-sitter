# Exact checks for gaugings of maximal supergravity in five dimensions

Self-contained programs with exact rational arithmetic. Only numpy and python-flint are needed. `programs/README.txt` says what each program does.

They support the statement: if the potential of maximal supergravity in five dimensions (embedding tensor in the 351 of E6(6), with an action, no gauging of the trombone symmetry) has a critical point with V not zero, then the gauge algebra is so(6), so(5,1), so(4,2), so(3,3) or su(3,1).

The workflow has one job for each program or class. A job passes only if the last line is `RESULT ALL CHECKS PASSED`. `controls.py` contains changed inputs that have to be rejected, among them a wrong set of simple roots for the class A2+2A1.
