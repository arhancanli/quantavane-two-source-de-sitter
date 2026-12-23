Programs for "Averaged energy in conformal field theories with a moduli space of vacua: a conditional theorem"
(Arhan Canli, Quantavane), version 1.0
https://github.com/arhancanli/quantavane-moduli-energy-bound

Python 3.9 or newer; one_particle.py needs numpy (python3 -m pip install numpy). Run them inside this folder.
The last line is RESULT ALL CHECKS PASSED, or RESULT CHECKS FAILED and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Each program contains controls: wrong statements that it has to reject. No proof depends on a program.

1. python3 coherent_state.py
   Exact arithmetic with polynomials. The field M + (|x|^2 + 3 t^2)/6 of Lemma 2: wave equation, symmetry, conservation and vanishing trace
   of the energy-momentum tensor, and the energy density. Controls: a wrong improvement coefficient, a wrong field, a wrong energy density.
2. python3 one_particle.py
   Part A, exact, d = 3 to 8: the linear functionals of a traceless symmetric tensor that the null rotations fix. Control: without the
   trace condition. Part B, exact: the coupling f of the free field and the Ward identity. Part C, floating point, not a proof: the free
   field in four dimensions with a Gaussian G; the lowest expectation value of A_R in the span of the vacuum and one particle for R = 1,
   10, 100, 1000. Control: the vacuum phi0 = 0.
