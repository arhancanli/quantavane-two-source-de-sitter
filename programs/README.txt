Programs for "The one-loop flow of projectable Horava gravity in 3+1 dimensions: all its fixed points, and its end at lambda = 1".
Needed: python 3.12, python-flint 0.9.0, numpy (prep.py, trajectory.py), a C and a C++ compiler. Start every program in this folder.
Every program ends with "RESULT ALL CHECKS PASSED" (status 0) or with an error. run_and_check.sh and expect_failure.sh check this.

Input: betas.txt, the 3143 coefficients of the polynomials (A.4) to (A.8) of arXiv:2110.14688v1, one per line: name n el e1 e2 e3 coefficient.

End point (Theorems 2 and 3), about one second each
  python3 cert_q.py ; python3 endpoint_second.py            (limit2.py is a module of the first)
Fixed points (Theorem 1), about ten minutes
  python3 gen.py ; python3 lift.py
  cc -O2 -o norm norm.c ; ./norm sys_inf.txt 290 70 inf.bin ; ./norm sys_fin.txt 520 110 fin.bin
  python3 recon.py inf.bin 290 inf reduced ; python3 recon.py fin.bin 520 fin reduced     (write Q_inf.txt, Q_fin.txt)
  python3 count.py ; python3 verify_elim.py inf ; python3 verify_elim.py fin ; python3 unique.py     (elim.py is a module)
Trajectories (Theorem 4), a few minutes
  c++ -O2 -std=c++17 -ffp-contract=off -o orbit orbit.cpp ; python3 prep.py
  ./orbit 84 AB ; ./orbit 84 BQ > orbit_BQ.log ; python3 cert_end.py orbit_BQ.log
  ./orbit 84 AB 1e-7 1      control with a changed coefficient, must end with RESULT NOT VERIFIED and status 1
  python3 trajectory.py 1e-10 orbit_BQ.log      numerical, prints the table of the paper
orbit.cpp uses double precision with outward rounding after every operation; it assumes that exp of the C library has a relative error below 4e-15.
