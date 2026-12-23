# Interval searches for one class of the paper (O6-planes with D4-branes), part 37

Work in progress. Nothing on this branch is a result, and it is not part of a release. Every job first runs its controls and stops if one of them fails.

**What is searched.** Sections 16 and 17 of the paper leave a class open: O6-planes along e1, e2, e3 and D4-branes along a unit vector d, on algebras given by a symmetric 3x3 matrix Q. Here only one part of rank three is treated: d is an eigenvector of Q and of the metric matrix P. With Q2, P2 the blocks on the plane orthogonal to d, the letters are k = -Q(d,d)/sqrt(det P2), l >= 1 with P2/sqrt(det P2) = diag(l, 1/l), j = 1/l, s = p1/sqrt(det P2), and the fields, all divided by powers of l so that they stay bounded. Lambda >= 0 and a positive D4 charge are assumed.

**What is left from the earlier runs (first program only).** Closed: 0.11142 <= k and 0.156906 <= |k| for k < 0, and 0.1 <= k <= 0.107. The cells here are the rest down to |k| = 0.003 (k < 0) and 0.004 (k > 0), and the charts at k = 0 for k >= 0, all with the second program. The first program for k > 0 runs in part 28.

**What is new.** The second program now contains all components of the B-field equation and the Bianchi identity of F4 (mask bits 22 and 23), and the sum of the two off-diagonal Einstein equations as one relation (bit 24). The earlier searches did not use them. The points of `b_eq.txt` satisfy only the equations of bits 22 and 23, those of `b_eq_shift.txt` are the same points shifted; the first must be kept and the second removed.

**Correction to part 28.** There 17 of 20 jobs stopped at a control: it tested the points of `b_eq.txt` with bit 24 switched on as well, which they do not satisfy. The control was wrong, not the program; it failed in the same way without optimisation. No search had started in those jobs.

**Two builds.** Every control now runs in an optimised and in an unoptimised build of the same source. Both must pass and print the same line. Three small cells of the search must also need the same number of boxes in both.

**Files.** `search/scal.cpp`: second program, four charts (s <= l or s >= l; Zc = P l or P s below or above 1). `search/nil.cpp`: the same relations blown up at the family of Minkowski solutions with Q = 0. `search/run.py HOURS CELLSECONDS` with `GROUP` and `SHARD`; `python3 search/run.py list` prints the number of cells.

**Output.** One line per finished cell, written at once, so a stopped job loses only the cells that were running. CELL EMPTY: no solution in this cell. SPLIT: time limit reached, the cell is cut in two. CLOSED: all parts of a starting cell are empty. UNDECIDED: small boxes are left, they are printed. LEFT: not reached. A range of k is closed only if all four charts are CLOSED for it.

**Rounding.** `scal.cpp`, `nil.cpp`: the processor rounds up, an interval is stored as (-lower, upper).

**Start box.** From the sum of the two diagonal Einstein equations (a), (b) in the comments of `scal.cpp`: |c|, |d|, |p12|, |p21|, l a2 <= 3.5, l g <= 3, l T <= 12, |x| <= 5.5, |y| <= 3.5, |l a11|, |a22/l| <= 5, squares of the fluxes <= 12, U^2 <= 1+k^2, 0 < e < 2.

**Not covered.** 0 < |k| < 0.003 for k < 0. There the program cannot finish: the limits l -> infinity with s/l -> 1, and l -> 1 near the family with Q = 0, need their own charts.
