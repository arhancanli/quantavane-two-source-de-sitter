Programs for "Proof of the quantum Penrose and reverse isoperimetric inequalities for charged rotating quantum BTZ black holes"
(Arhan Canli, Quantavane), version 1.0
https://github.com/arhancanli/quantavane-quantum-btz-inequalities

Python 3.9 or newer; check_identities.py needs python-flint (python3 -m pip install python-flint). Run them inside this folder.
Each needs about a second. The last line is RESULT ALL CHECKS PASSED, or the number of failed checks and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Equation numbers are those of the paper; S1 = arXiv:2506.19941v3, S2 = arXiv:2406.17860v1.

1. python3 check_identities.py
   Exact rational functions of t, p, w, c. Equations (3), (5), (7), the first law (8) in three directions, (11) and formula (12).
   Controls: wrong coefficients in (5) and (12); the charge and the potential with the factors printed in S1 (2.42), (2.45).

2. python3 check_definitions.py
   Exact fractions; starts from the functions H, G and the definitions of M, S, J, Q, c_3, P_3 only. The derivatives of M at 80 rational
   points give T, Omega_H, Phi and V_3 and are compared with (9), (12) and with printed formulas of S1 and S2 (Section 6 of the paper).
   The theorems are tested at 2500 random rational points, and the sharp cases are computed exactly.
   Controls: a wrong coefficient in (12); the factor 2/(1+a^2 x_1^2/r_+^2) left out; S2 (42), (43) with only one of two changes.

The proofs do not depend on the programs.
