# Interval searches for one class of the paper (O6-planes with D4-branes): the corner k -> 0 with repaired charts

Work in progress. Nothing on this branch is a result, and it is not part of a release. Every job first runs its controls and stops if one of them fails. **A job is green only if every starting cell of its shard is closed; one undecided box or one unfinished cell makes it red.**

**What is searched.** Sections 16 and 17 of the paper leave a class open: O6-planes along e1, e2, e3 and D4-branes along a unit vector d, on algebras given by a symmetric 3x3 matrix Q. Here only one part of rank three is treated: d is an eigenvector of Q and of the metric matrix P. Letters: k = -Q(d,d)/sqrt(det P2), l >= 1 with P2/sqrt(det P2) = diag(l, 1/l), j = 1/l, s = p1/sqrt(det P2), and the fields. Lambda >= 0 and a positive D4 charge T are assumed. Range: |k| <= 0.01, both signs, k = 0 included.

**Why again.** The charts of part 48 cannot close: some cells stop at ends that are no limits of solutions, because letters were divided by the wrong power of the scale. By the Einstein equation (c), l a11, a22/l and the half trace and half difference of Q2 (all times 1/l^2 where l appears) are of second order, not of first order. `search/nil.cpp` has new letters of the right order. Two ends l -> infinity with Sigma of order one (a22/l -> -1 and a22/l -> 0) have their own charts.

**Sigma** is the sum of all letters that vanish at the Minkowski solutions with Q = 0; T^2 = Sigma, or Sigma h^2 after the second blow-up; B = (1/2l) times the difference of the eigenvalues of Q2.

| program | cells | region |
|---|---|---|
| `scal` | outer, 16 a sign | Sigma >= 0.09, four charts (s <= l or >= l; P l, P s below or above 1) |
| `nil` | s >= l, l >= 2: 4; l <= 2, `BM=1` B >= T^2, `BM=2` B <= T^2: 8 | Sigma <= 0.09 |
| `nil PS=1` | 8 | s <= l, s/l <= Sigma |
| `nil PS=2`, `BM=1`, `BM=2` | 16 | s <= l, s/l >= Sigma, B >= T^2 or <= T^2 |
| `nil H2=1` | 15 | second blow-up at l, P s (P l) -> infinity; `QH=1`, `QH=2`: T^2/B below or above h |
| `nil LB=1` | 2 | the end l -> infinity, s/l -> 1, a22/l -> -1, U, c -> 0 |
| `nil BIG=1` | 8 | the end l, P l -> infinity, a22/l -> 0, U, c -> 1 with Sigma of order one (0.09 to 10.9), s/l >= 0.25 |

`JR=a:b` restricts j; with `H2=1` and `LB=1` it restricts j/h or j/rho, which runs over all of [0,1]. The cells are a complete cover for each sign of k (`GROUP=pos`, `GROUP=neg`, 77 cells each); nothing is taken over from earlier runs.

**New relations.** (KR), an exact consequence of (U), (Phi), (r): (f-sU)(P k^2 (f+sU)+e) = l c(1-c)+j d(1-d)-sU(1-U)-l p21^2-j p12^2+eta-2(eta-eta'), f = lc+jd. The sum rule (SUM): l^-2 (l(C)-2l(E)-l(V)+(a)) + (b) - (c)/l, in which every term but one has a fixed sign. e(2-e) = R^2 + P l (each term of (V)), which bounds the products of Q2 and H without P. Forms of (c), (d), (I), (X), (B21), (Bd) and of the F4 identity in which no unbounded letter stands beside a constant.

**Controls.** Known solutions (33 with Lambda < 0, 14 with Lambda > 0 and negative charge) are kept in every chart, the same points shifted by 3e-4 are removed, solutions with the sign of kappa reversed are removed; optimised and unoptimised builds print the same line. New: (W) random wide boxes around each known solution are contracted, and the solution must still be inside; `startbox.py` climbs to the largest value of every letter inside the inequalities of the hand proof and compares it with the start box printed by the program, with seven planted errors that must be seen; `member.py` tests that the cells cover the corner, with five planted gaps. With the oldest list of relations two corners must not come out EMPTY.

**Files and output.** `search/run.py HOURS CELLSECONDS` with `GROUP`, `SHARD=i/n`; `run.py controls`; `run.py list`. One line per finished cell, written at once: CELL EMPTY, SPLIT, CLOSED, UNDECIDED (the boxes are printed), LEFT. Rounding: the processor rounds up during the whole run.
