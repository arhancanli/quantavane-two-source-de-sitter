# Positivity of A L^2 + 9/4 at every Kaluza-Klein level, ball arithmetic and exact integers
ball.py KEY ...: for the vacua (a) to (f) of arXiv:2011.06600, Table I (and G2, and the SO(7) point so7 as control, which must be refused).
A = M0 - G^ij T_i T_j + N^i T_i with M0 = L^2 (24 Hess V + Pi0^T Pi0/6), G = L^2 S^-T S^-1 on the 21 rotations, N = L^2 (-4 X_CA^B + 24 X_AB^C)[P_I,P_J]_AB/2, L^2 = -3/(2V).
1. Point: Newton from the printed digits of Table I; existence of an exact critical point next to it by Newton-Kantorovich; V must equal the superpotential formula.
2. Levels >= l0: the 1540 x 1540 matrix of the lemma, in 8 blocks. Levels below l0: polynomials of degree l0-1 and l0-2 in seven variables, in 8 blocks each.
3. Each block is rounded to multiples of 2^-40 with checked error, then A - 2^-10 = L L^T + R is verified in exact integers and R is bounded row by row.
4. Tests: all printed level 0 masses and V of arXiv:2011.08542 (input.json), the closed level 1 spectrum (18) of 2011.06600 at the G2 point.
One job per vacuum. The numbers |gradient|, beta, K3, eta of the Newton-Kantorovich step are printed before it is tested; all norms there are taken from upper bounds of the balls.
Needs numpy and python-flint. Expected time a few minutes per vacuum, longest for (c). Last line: RESULT.
