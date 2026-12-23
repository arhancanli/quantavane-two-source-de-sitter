Programs for "Which entropy inequalities pass from bulk matter to the boundary? A finite criterion, three parties, and Ingleton's
inequality" (Arhan Canli, Quantavane), version 1.0
https://github.com/arhancanli/quantavane-bulk-entropy-inequalities

Python 3.9 or newer, standard library only, integers and fractions only. Run them inside this folder; each needs a few seconds at most.
The last line is RESULT ALL CHECKS PASSED, or the number of failed checks and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Each program contains controls: wrong statements that it has to reject.

1. python3 check_certificates.py            data: certificates.json, inequalities.json
   Theorems 4, 5 and 6(a). The program only adds up the rows that are listed in the data file and compares the sum with the form
   required by Theorem 1(b). It searches for nothing. Ingleton: 14 identities for 32 choices. Cyclic inequalities for 3, 5 and 7
   parties: 4, 8 and 18 identities for 8, 32 and 128 choices. F1: 56 identities for 128 choices.
   Controls: a changed weight, a changed choice, a missing term, strong subadditivity alone, negative weights.

2. python3 check_states.py                  data: states.json, inequalities.json
   The state of 14 qutrits (Theorem 2) and the three states of Table 2 (Theorem 6(b)). The program builds the stabiliser generators of
   each block, checks that they commute and are independent, computes the entropies of all regions as ranks, checks strong
   subadditivity and all bulk instances of all eight classes of five-party inequalities, and evaluates the boundary value.
   python3 check_states.py 0 checks the first state only; 1, 2, 3 the others. The state for F4 is an example of our own; the failure of
   F4 was shown by Yifeng Li, doi:10.5281/zenodo.25553826, with a much smaller state.
   Controls: monogamy fails in the bulk of the first state; an altered table, an altered tableau and a code that is not a perfect
   tensor are rejected.

3. python3 check_three.py
   Theorem 2 and Corollary 3, which are proved by hand in the paper; this is a test. The identity of the first half for seven affinely
   independent weights (it is affine in the weights), the construction of the second half for 40 random weights with all 1024 bulk
   instances, and Corollary 3 for six values of t.
   Controls: weights without a strict triangle, a wrong identity, the 14-qutrit state for t = 1/8.
