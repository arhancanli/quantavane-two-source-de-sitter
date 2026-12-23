Programs for "De Sitter solutions of the smeared type II equations with two intersecting source sets"
(group manifolds, constant fluxes, smeared sources)
Arhan Canli, Quantavane, preprint, version 3.3, 23 December 2026

Needs Python 3 with numpy, mpmath and python-flint (tested with python-flint 0.9.0). Each command runs in seconds to about a minute and
under 150 MB; the searches in o6d4 take longer (see below) and need a C++ compiler (clang++); o4d6_curves/second.py controls takes some minutes. Lam is the cosmological constant, R_{mu nu} = Lam g_{mu nu}; g_s is absorbed in the RR fluxes; t = g_s T10/(p+1).
Class names are those of arXiv:2201.04152: m57 = O5 along 12 and O7 along 2456, s66 = O6 along 123 and O6 along 145,
s55 = O5 along 12 and 34, m46 = O4 along 4 and O6 along 123, m4 = O4 along 4 and D6 along 123, s6 = O6 along 123 and D6 along 145 (the paper and the programs for it use D6 along 345, the same up to
the names of e1 and e3).

Files for the solution with O6/D6 (Section 3 of the paper; the D6 charge is -T, T > 0)
  hand6.py             the nine equations and the Einstein equation in plain arithmetic, both sides, with the printed numbers; start here
  point6.json          the ten numbers r, s, A, C, F0, p1, p3, h, k, m with 100 digits, r = -1/2 (data only)
  cert6.py             the nine equations are the whole system (exact, compared with programs A and B, with a control), and the interval existence test
  check6.py            second program, written separately, standard library only: all equations coded from the text at random rational points, its own
                       existence test with exact fractions, and the frame in sl(2,R)+sl(2,R)
  curvecert.py         Proposition 6: the curve of solutions and its tachyon, ball arithmetic; arguments r0 r1 and a bound for the number of boxes
  size6.py             the algebra of the size bound (Proposition 6'): exact identities, volume factors, and the inequalities at r = -1/2
  killing_bound.py     Theorem 20: the identities behind the bound from the Killing form, exact fractions, random fields, with a control
  tach.py              the potential in five fields: V=Lam and zero gradient (exact), and the bound for the tachyon at r = -1/2
  second_variation.py s6   floating point: the full mass matrix, 35 fields

Files for the solutions with O4/D6, O5/D5 and O5/D7 (Sections 4, 5, 13 and 14 of the paper; T = -t6)
  torus_point.txt, torus_point60.txt   the 24 numbers of the O4/D6 solution with 20 and with 60 digits
  torus_hand_check.py       the 24 printed equations in plain arithmetic, both sides, with the printed numbers
  torus_printed_system.py   the same equations: they are the whole system (exact, compared with programs A and B), and the interval existence test
  torus_sparse_point.py     the second member of the family, 22 numbers and 22 equations, the solution that is proved in Lean: both sides of each equation,
                            the same span as programs A, B and the equations in ../lean/QGdSToCfg.lean (exact), the interval existence test, a second program, a tachyon
  torus_coframe.py          the metric on the six-torus: structure equations, periods, O4 involution, D6 leaves
  torus_cert.py             all residuals of program A or B over the rationals, the linear relation, and the interval existence test
  torus_dual.py             T-duality along e3 (O5/D5) and e6 (O5/D7): the dual systems span the same space of polynomials, exact, program A or B
  torus_points_cd.py        programs C and D at the three points
  torus_second_equations.py second program, written separately from appendix B of arXiv:2201.04152; shares no code with A to D (module)
  torus_second_validate.py  it reproduces two solutions printed in that paper; their numbers are in torus_second_published.txt
  torus_second_points.py    its residuals at the three points after Newton iteration with 300 bits, for all signs of the T-duality rules
  torus_second_cert.py      its own existence test: rank, linear relation, interval test
  torus_second_geometry.py  the algebras, the period, the conditions on the D-branes
  torus_second_table.py     the table printed in paper/main.tex against the 60 digits
  torus_potential.py        the four-dimensional potential from scratch, its gradient in 84 directions, and a control; shares no code with the others
  torus_tachyon_cert.py     Proposition 12: second derivative of the potential in one direction, in ball arithmetic, for the three solutions
  torus_coupling.py         Proposition 14: kappa and the constants in ball arithmetic; the count of the O4-planes on 1500 random lattices
  torus_family.py           floating point: the first two of the three known surfaces of O4/D6 solutions (proofs for all three: o4d6_curves), their smallest t4, |t6|, kappa, and the smallest mass^2/V at sampled points
  torus_branch2.txt         a point on the second surface (starting point for torus_family.py)
  torus_dual_frame_constants.py  Section 14: all constants in ball arithmetic, and the exponents of the rescaling in Proposition 15
  torus_dual_frame_integers.py   Section 14, the example with n_1 = 20: Newton iteration from the 18 integers and five-digit data (torus_dual_frame_start.txt),
                            T-duality and S-duality, coupling, shortest loops, the periods that are not on the list, the flux of actual O4-planes
  torus_dual_frame_check.py second program for the example, written separately; reads torus_dual_frame_solution.txt (17 digits)
  torus_dual_frame_exclusion.py        Proposition 19: exact certificates for the 12 + 3 frames
  torus_dual_frame_exclusion_check.py  second program for Proposition 19: rational simplex method, and a control without Proposition 18
  torus_search_minima.py    floating point: the search of version 1.2 for O4/D6, with a description of the minima where it stops
  torus_search_restricted.py  floating point: the search with the structure of Proposition 8 put in; more than half of the starts converge

Files for the other solutions and the theorems
  points.py            the O5/O7 and O6/O6 solutions as printed in the paper (data only)
  equations_a.py       program A: the ten-dimensional equations with exterior algebra (module)
  equations_b.py       program B: the first variation of the potential with explicit tensors; no code shared with A (module)
  equations_c.py       program C: appendix B of arXiv:2201.04152 with its signs; no code shared with A or B (module)
  classes.py           field content from the O-plane parities, and the polynomial systems with A or B (module)
  hand_check.py        the twelve equations of the O5/O7 point in plain arithmetic
  cert.py              span of all residuals of A and of B over the rationals, and the interval (Krawczyk) existence test
  cert_c.py            the same with program C
  check_points_c.py    the printed numbers in program C, all signs of the sources, and Newton iteration with 60 digits
  validate_c.py        program C on all 54 solutions printed in arXiv:2201.04152; needs the text of that paper (not included)
  potential_check.py   program D: the potential, its gradient in all directions, the Bianchi identities, and a control
  second_variation.py  floating point: mass matrix at the O5/O7, O6/O6, O4/D6 and O6/D6 points (the tachyons), with all off-diagonal metric moduli that
                       the projections allow; versions 1.0 to 1.2 of this program left some of them out, which does not change the smallest eigenvalues
  lattice_check.py     the pentagon group, the surface of genus 5, the involutions, the frame of the O5/O7 point
  check_nogo.py        exact identities for the theorems on s55 and m46, including the T-duality step
  check_m4.py          exact identities for Proposition 8 (O4-planes with D6-branes)
  random_search.py     floating point: the random searches of version 1.2; they missed the solutions with O4/D6, O5/D5, O5/D7 and O6/D6
 Section "Flux quantisation and size" (O5/O7 and O6/O6):
  quant_o5o7.py        O5/O7: constants and bounds in interval arithmetic, cone-point signatures, the examples
  quant_identities.py  exact arithmetic: invariant cohomology, H=dB, the Page forms, the Killing form; interval numbers for O6/O6 at v=1.029
  quant_family.py      O6/O6, floating point: the family followed to both ends, the bounds, the list of integers for surface groups
  quant_check_o5o7.py  second program for O5/O7, written separately: coupling from Stokes and from volumes, sizes for products of triangle groups
  quant_check_o6o6.py  second program for O6/O6, written separately: own equations, own continuation, the 19 solutions

Folder o6d4: O6-planes along 123 with D4-branes along a unit vector d of <e4,e5,e6>, class m6 (Section 16; the D4 charge is -T, T > 0)
  matrix_form.py       from the matrices Q, P, phi, chi to brackets and fluxes in an orthonormal frame (module)
  structure.py         Theorem 22: its identities, the Bianchi identities and the F4 equation in matrix form, exact fractions at random points off the solution set
  sector.py            Theorem 24: the nine equations against program A, the short equations and the identities of the proof (exact), and a solution with Lam = -1 as a control
 Theorem 23, rank one:
  fields.py            the fields in 15 letters and the 18 relations (module)
  reduction.py         every solution of rank one has these fields: 19 linear equations, each with the monomial by which it is divided
  relations.py         the 18 relations as combinations of the 19 remaining equations, the identities used in the bounds by hand, the sign changes; writes relations.txt
  constraints.py       each of the 99 + 94 lines of system_S.txt and system_U.txt from the 18 relations; constraints.txt has all lines with their proofs
  first.cpp            program 1: branch and bound with intervals, round to nearest and then one step outward after every operation
  second.cpp           program 2, separately written: directed rounding, own propagation and own bisection rule; reads system_S_91.txt and system_U_86.txt and derives the other 8 lines
  search.py            compiles and runs one of them on the 17 slices of the regions region_Q.txt, region_V.txt, region_S.txt
  rounding.py          control: the interval operations of both programs against exact rational arithmetic, with a deliberately wrong product
  controls.py          control: points inside the regions that solve all relations but two, K1 and one other (relaxed_points.txt), points near the open end, arbitrary points;
                       the programs must keep them when the lines are relaxed and discard them when they are not
 Format of system_*.txt: number of variables and of lines; names of the variables; then for each line its name and number of terms, and for each term the coefficient, the number of factors, and pairs (variable, exponent).
 Format of region_*.txt: variable, lower end, upper end, weight in the choice of the variable that is cut.
 Floating point, for the open part (no proof):
  rank3_search.py      rank three, all 15 letters: random starts (rank3_search.cpp); every zero is put into program A
  rank2_search.py      rank two, F6 = 0: random starts inside the bounds for T > 0

Commands and expected last lines
  python3 hand6.py                      RESULT equations 9 unknowns 10, the same with the Ricci tensor, largest difference 1.5e-11 below 1e-9: True
  python3 size6.py                      RESULT identities exact: True | control fails: True | volume factors r1 and R r1 to 1e-9: True | chain at r=-1/2: True
  python3 cert6.py                      RESULT span dimension 9 for A, B and the nine printed equations: True | control differs: True | certified zero ...: True | t>0 and T>0: True
  python3 check6.py                     RESULT same span: True | control differs: True | certified zero with t>0 and T>0: True | frame in sl(2,R)+sl(2,R) gives all brackets: True
  python3 killing_bound.py              RESULT all identities True
  python3 tach.py                       RESULT V=Lam and zero gradient follow from the nine equations (exact): True | mass^2 below -3.95 Lam at r=-1/2: True
  python3 curvecert.py -97/100 -3/100 120       RESULT r in [-97/100,-3/100] complete: True | contains the point r=-1/2: True | T > 8 Lam: True | mass^2 below -2.87 Lam everywhere: True
  python3 curvecert.py -999/1000 -1/1000 300    RESULT r in [-999/1000,-1/1000] complete: True | contains the point r=-1/2: True | T > 8 Lam: True | mass^2 below -0.31 Lam everywhere: True
  python3 torus_hand_check.py           RESULT equations 24 unknowns 24 largest difference 6.5e-11 below 1e-9: True
  python3 torus_printed_system.py       RESULT same span as programs A and B: True | certified zero of the 24 printed equations: True | ...: True
  python3 torus_sparse_point.py         RESULT equations 22 unknowns 22, sides agree to 1e-9: True | ... | all: True
  python3 torus_dual_frame_constants.py RESULT constants as printed: True | rescaling: True
  python3 torus_dual_frame_integers.py  RESULT field equations below 1e-11: True | 18 even integers to 1e-6: True | ... | all: True
  python3 torus_dual_frame_check.py     RESULT field equations below 1e-11: True | integers to 1e-6: True | ... | all: True
  python3 torus_dual_frame_exclusion.py RESULT frames 12 + 3, without certificate 0, certificates that do not use Proposition 18: 6
  python3 torus_dual_frame_exclusion_check.py  RESULT frames 24 (12 classes) + 3; allowed: 0 and 0; control without Proposition 18: 12 and 3
  python3 torus_coframe.py              RESULT all defects below 1e-12: True
  python3 torus_cert.py A               RESULT O4/D6, program A certified zero: True | t4>0: True | D6 charge negative: True
  python3 torus_cert.py B               RESULT O4/D6, program B certified zero: True | t4>0: True | D6 charge negative: True
  python3 torus_dual.py A               RESULT program A, both dual systems equivalent to the O4/D6 system: True
  python3 torus_dual.py B               RESULT program B, both dual systems equivalent to the O4/D6 system: True
  python3 torus_points_cd.py            RESULT program C, largest residual over the three solutions below 1e-11: True
  python3 torus_second_validate.py      RESULT both published solutions reproduced, residuals below 1e-40 after Newton iteration: True
  python3 torus_second_points.py        RESULT all residuals of (a), (b), (c) below 1e-60 after Newton iteration: True
  python3 torus_second_cert.py          RESULT rank 25 syzygies 1 | certified zero, t4>0>t6, with either Einstein component removed: True
  python3 torus_second_geometry.py      RESULT all defects below 1e-12: True
  python3 torus_second_table.py         RESULT entries 24 largest deviation from the 60-digit point 4.6e-13 residual of the printed table 6.5e-11
  python3 torus_potential.py            RESULT V=1 and gradient below 1e-5 at the solution: True; control shows a gradient above 0.01: True
  python3 torus_tachyon_cert.py         RESULT an eigenvalue of the mass matrix below -3.36 V at the three solutions: True
  python3 torus_coupling.py             RESULT constants as printed: True; 1500 lattices, density formula right on all: True, bound never violated: True
  python3 torus_family.py               RESULT points 733 | smallest mass^2/V below -2.7 on all: True | ... | dimension 2: True     (the count can depend on the machine)
  IT=4000 python3 torus_search_minima.py m4- 60 5    counts depend on the machine; the run quoted in the paper is logs/torus_search_minima_seed5.log
  python3 torus_search_restricted.py 40 1            counts depend on the machine; the run quoted in the paper is logs/torus_search_restricted_seed1.log
  python3 hand_check.py                 RESULT largest difference 6.8e-09
  python3 cert.py m57                   RESULT m57 certified zero: True, both O-plane charges positive in the box: True
  python3 cert.py s66                   RESULT s66 certified zero: True, both O-plane charges positive in the box: True
  python3 cert_c.py                     RESULT s66 certified zero: True , both charges positive: True      (the same line for m57 above it)
  python3 check_points_c.py             RESULT s66 largest residual of all equations below 1e-55: True     (the same line for m57 above it)
  python3 validate_c.py paper.txt       RESULT solutions 54 with rel residual > 5e-5: []
  python3 potential_check.py            RESULT done; the control (one number changed by 1%) must show a gradient above 0.01
  python3 second_variation.py m57 s66 m4 s6   RESULT done  (smallest mass^2/V: -3.833 for m57, -3.772 for s66, -4.067 for m4, -4.029 for s6, by finite differences)
  python3 lattice_check.py              RESULT all true: True
  python3 check_nogo.py A               RESULT program A ok 27 bad 0
  python3 check_nogo.py B               RESULT program B ok 27 bad 0
  python3 check_m4.py A                 RESULT program A ok 21 bad 0
  python3 check_m4.py B                 RESULT program B ok 21 bad 0
  python3 random_search.py C5577 10     number of starts that converge (HITS) depends on the machine; C5577 is a control class with known solutions
  IT=3000 python3 random_search.py m57 60 3      the search that finds the O5/O7 point
  python3 quant_o5o7.py                 RESULT g_s >= C/24 = 0.5737544 (surface groups), C/168 = 0.08196492 (all lattices)
  python3 quant_identities.py           RESULT all true: True 11
  python3 quant_family.py               RESULT tuples 15 solutions 19  g_s >= 28.5
  python3 quant_check_o5o7.py           RESULT done     (C 13.7701065 twice, kappa0 0.00175094548, D/(sqrt gs ls)=3.4015)
  python3 quant_check_o6o6.py           RESULT tuples 15 solutions 19 min g_s 28.543

  python3 o6d4/structure.py             RESULT Theorem 22, 84 exact checks at random points of rank 0 to 3, all true: True
  python3 o6d4/sector.py                RESULT nine equations exact: True | identities exact: True | control with Lambda < 0 and T > 0 is a solution: True
  python3 o6d4/reduction.py             RESULT 19 unknowns fixed by linear equations: True | 19 residuals left: True
  python3 o6d4/relations.py             RESULT 18 relations proved over Q: True | identities of the bounds: True | signs: True
  python3 o6d4/constraints.py           RESULT all 99 + 94 lines proved over Q, all changed lines rejected: True
  python3 o6d4/search.py first          RESULT program 1: slices EMPTY 17 of 17 | regions cover: True | derived lines agree: True | boxes 597633      (about 2 minutes)
  python3 o6d4/search.py second         RESULT program 2: slices EMPTY 17 of 17 | regions cover: True | derived lines agree: True | boxes 754985      (about 3 minutes)
  python3 o6d4/rounding.py              RESULT violations: program 1 0, program 2 0 | the flawed product is seen: True
  python3 o6d4/controls.py              RESULT C1, 12 points, both programs keep the relaxed solutions and discard the others: True | C2, C3: no point lost: True | the flawed product loses points: True
  python3 o6d4/rank3_search.py 3000 3 -1 1      control, T < 0: 13 zeros here; the run quoted in the paper has 23027 starts, 117 zeros
  python3 o6d4/rank3_search.py 3000 1 1 -1      control, T > 0 and Lam = -1: 28 zeros here; the run quoted in the paper has 50431 starts, 394 zeros
  python3 o6d4/rank3_search.py 170432 2 1 1     T > 0 and Lam = 1: zeros 0 (some minutes)
  python3 o6d4/rank2_search.py 1 50 1           arguments sign of T, seconds, seed; counts depend on the machine; -1 is the control

  python3 o4d6_sum_rule.py              RESULT sum rule, weights and one D6 set, exact over Q: True | controls fail: True      (Theorem 31, Proposition 32)
  python3 o4d6_tilt.py                  RESULT three identities exact over Q: True | control fails: True      (Theorem 33)
  python3 o4d6_normal_form.py           RESULT the 21 equations are equivalent to all equations at four values of a: True | control fails: True      (Section 18)
  python3 o4d6_third.py                 RESULT same span over Q: True | control differs: True | certified zero of the 21 equations, radius 2^-100: True | ... | Theorem 33 does not apply: True      (Theorem 34)
  python3 o4d6_curves/exact.py          RESULT for every a: printed equations and charts: same span over Q: True | printed equations and all ten-dimensional equations: same span over Q: True | controls differ: True      (Section 18)
  python3 o4d6_curves/table.py          RESULT table: scalars 33, entries different from zero 4231, largest 4, multiples of 1/8: True
  python3 o4d6_curves/first.py 1        RESULT first program, family 1: one curve over all a^2 in (8,oo), T>0: True | |C|^2/t4 in [0,0.067]: True | mass^2 <= -2.82 V for a^2>=10: True      (Theorem 37; the same with 2 and 3)
  python3 o4d6_curves/first.py controls     RESULT first program, controls: one coefficient changed, not joined: True | upper chart of another family, not joined: True | random directions, no negative bound: True
  python3 o4d6_curves/second.py exact   RESULT second program, exact part: 22 independent equations: True | ... | controls differ: True
  python3 o4d6_curves/second.py 1       RESULT second program, family 1: one curve over all a^2 in (8,oo), T>0: True | |C|^2/t4 in [0,0.067]: True | mass^2 <= -2.82 V for a^2>=10: True      (Theorem 37; the same with 2 and 3)
  python3 o4d6_curves/second.py controls    RESULT second program, controls: one constant changed, not joined: True | lower half of another family, not joined: True | random directions, no negative bound: True      (some minutes)
                                        the folder has its own README.md
  python3 o6d4/rank2_system.py          RESULT algebra, base relations and all 30 lines proved over Q for the three sign cases, changed lines rejected: True      (Lemma 26)
  python3 o6d4/rank2_bounds.py          RESULT all constants of Lemmas 28 to 30 hold: True
  python3 o6d4/rank2_box.py first ++    RESULT program 1, signs ++: pieces EMPTY 10 of 10 | pieces cover the range of e: True | start boxes contain the bounds of the lemmas: True | boxes 29856176
                                        the same with +- (10 of 10, boxes 30129908) and -+ (9 of 9, boxes 15456991); second: 9 of 9 (966331), 9 of 9 (1494409), 7 of 7 (871253); the numbers of boxes can depend on the compiler
  python3 o6d4/rank2_controls.py        RESULT 36 points: (a) lost 0 and 0 of them | (b) said EMPTY 0 and 0 times | (c) EMPTY without the constants, both programs: True | (d) the false cut loses all points and says EMPTY each time: True
  Files: o4d6_lib.py (forms, potential, normal form), o4d6_third_point.txt, o6d4/rank2.eq (the system), o6d4/rank2_points.txt (points for the controls), o6d4/rank2_first.cpp and rank2_second.cpp (the two search programs).

What the programs do not do: the case distinctions, the parity arguments and the inequalities of the no-go proofs, the group theory of
the lattice sections, the proofs of Propositions 9 to 11, Lemma 13 and Propositions 14, 15, 17 and 18, and of Theorem 16, are done by hand in the paper.
The same holds for Lemmas 26 to 30 except the identities and the constants, for the normal form in Section 18, and for Propositions 35 and 36; and for the steps in the proof of Theorem 37 that are not bounds on intervals.
The same holds for the proofs of Theorems 22 and 24, and for the steps 1, 2 and 5 of the proof of Theorem 23; there the programs check the identities.
The output of the programs for Sections 3, 14 and 16 and of torus_sparse_point.py is in logs/, except that of the searches o6d4/search.py and o6d4/rank2_box.py and of o6d4/rank2_controls.py: it is in the public log of the workflow.
