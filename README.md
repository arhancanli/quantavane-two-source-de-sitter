# Interval searches for one class of the paper (O6-planes with D4-branes), part 39

Work in progress. Nothing on this branch is a result, and it is not part of a release. Every job first runs its controls and stops if one of them fails.

**What is searched.** Sections 16 and 17 of the paper leave a class open: O6-planes along e1, e2, e3 and D4-branes along a unit vector d, on algebras given by a symmetric 3x3 matrix Q. Here only one part of rank three is treated: d is an eigenvector of Q and of the metric matrix P. The letters are those of part 37: k = -Q(d,d)/sqrt(det P2), l >= 1 with P2/sqrt(det P2) = diag(l, 1/l), j = 1/l, s = p1/sqrt(det P2), and the fields. Lambda >= 0 and a positive D4 charge are assumed.

**This part: only the corner k -> 0 from below, |k| <= 0.01.** Part 37 runs 0.003 <= |k| <= 0.157 (k < 0) and k > 0. Sigma is the sum of all letters that vanish at the Minkowski solutions with Q = 0. `scal` treats |k| <= 0.01 and leaves out the boxes with Sigma <= 0.01. `nil` treats Sigma <= 0.01 with letters divided by powers of t = sqrt(Sigma), so that k = 0 is an ordinary face of the box.

**What is new.** (i) Three relations that follow from the field equations but were not in the lists. Bit 25: kappa T - W >= (2 Lambda + T + k0) mu^2, where F4 = kappa Q2 J, W = |F4|^2 and mu is the off-diagonal entry of P2 in the frame in which Q2 is diagonal, and w tau with (w tau)^2 = P s W tau. Bit 26: the sum rule l(C)-2l(E)-l(V)+(a). Bit 27: the combination (8) of the off-diagonal Einstein, B-field and Bianchi equations, whose leading term is 8 b^2 (2b = difference of the eigenvalues of Q2). (ii) In `nil`, the trace of Q2 is a letter of second order. (iii) Two charts near l = 1: b >= t^2 (`BM=1`) and b <= t^2 (`BM=2`), used for j >= 1/2 and s >= l. (iv) For s <= l one relation that ties x y/s to the trace of Q2.

**Controls.** Each runs in an optimised and in an unoptimised build of the same source. New here: 14 solutions of all equations with Lambda > 0 and negative D4 charge (both signs of k) must be kept by all relations except the two that use a positive charge; the same points shifted by 3e-4 must be removed; solutions with the sign of kappa reversed must be removed; with the oldest list of relations the corner must not come out EMPTY.

**Charts.** s >= l or s <= l; P s (or P l) below or above 1. For s <= l: s/l <= Sigma (`PS=1`) or >= Sigma (`PS=2`). `H2=1`: second blow-up at l, P s (P l) -> infinity. `JR=a:b` restricts j. The corner is closed only if all 50 starting cells are CLOSED.

**Files, output, rounding.** As in part 37. `search/run.py HOURS CELLSECONDS` with `GROUP=zneg`, `SHARD=i/8`; `python3 search/run.py controls`; `python3 search/run.py list`. One line per finished cell, written at once. CELL EMPTY, SPLIT, CLOSED, UNDECIDED (the boxes are printed), LEFT.

**Start box.** As in part 37; in the charts near l = 1, from equation (C) with Sigma <= 0.01: |j al| <= 1.5 t^2, hence |l a11| <= 10.1, |a22/l| <= 2.6, |x|, |y| <= 6.4, l a2 <= 4 in units of b/j or t^2.
