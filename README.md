# The vacuum P23715872 of arXiv:2011.08542: A L^2 + 9/4 > 0 at every Kaluza-Klein level
Key g: AdS4 x S^6 vacuum of massive IIA supergravity with symmetry U(1), V = -23.715872. Mass operator A = M0 - G^ij T_i T_j + N^i T_i with M0 = L^2 (24 Hess V + Pi0^T Pi0/6), G = L^2 S^-T S^-1 on the 21 rotations, N = L^2 (-4 X_CA^B + 24 X_AB^C)[P_I,P_J]_AB/2, L^2 = -3/(2V).
## ball22.py KEY (ball arithmetic and exact integers)
1. Point: S = exp(phi) in the 22 scalars invariant under two sign changes, Newton to below 1e-45, then Newton-Kantorovich on the slice orthogonal to the gauge directions; the slice and the gauge directions together span the sector (checked).
2. Levels >= 7: the 1540 x 1540 matrix of the lemma in 4 blocks. Levels 0 to 6: polynomials of degree 6 and 5 in seven variables, 4 blocks each, dimension up to 16260.
3. Each block is rounded to multiples of 2^-40 with checked error; then A - c = L L^T + R is verified in exact integers and R is bounded row by row (c = 2^-10 for the lemma, 2^-5 for the levels).
   For the large blocks L is cut into two integer parts; their products are formed in double precision with all partial sums below 2^53 (asserted), so they are exact.
4. Tests: all printed level 0 masses and V of the paper for g; the closed level 1 spectrum (18) of arXiv:2011.06600 at the G2 point; control so7 (SO(7) point, -12/5 at level 0) must be refused.
Needs numpy, scipy, python-flint and about 7 GB of memory. Last line: RESULT.
## second_cert.py g auto (second program, floating point)
Evaluates (4.40) of arXiv:2009.03347 term by term from its own construction of the 56, does the reordering itself, own lemma parameters, eigenvalues instead of factorisations. A check without error bounds. Last line: RESULT 2.
