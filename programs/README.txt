Programs for "De Sitter solutions of the smeared type II equations with two intersecting sets of orientifold planes"
(group manifolds, constant fluxes, smeared sources)
Arhan Canli, Quantavane, preprint, version 1.1, 23 December 2026

Needs Python 3 with numpy, mpmath and python-flint (tested with python-flint 0.9.0). Each command runs in seconds to about a minute and
under 100 MB. Lam is the cosmological constant, R_{mu nu} = Lam g_{mu nu}; g_s is absorbed in the RR fluxes; t = g_s T10/(p+1).
Class names are those of arXiv:2201.04152: m57 = O5 along 12 and O7 along 2456, s66 = O6 along 123 and O6 along 145,
s55 = O5 along 12 and 34, m46 = O4 along 4 and O6 along 123, m4 = O4 along 4 and D6 along 123.

Files
  points.py            the two solutions as printed in the paper (data only)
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
  second_variation.py  floating point: mass matrix at the two points (the tachyons)
  lattice_check.py     the pentagon group, the surface of genus 5, the involutions, the frame of the O5/O7 point
  check_nogo.py        exact identities for the theorems on s55 and m46, including the T-duality step
  check_m4.py          exact identities for the proposition on O4-planes with D6-branes
  random_search.py     floating point: the random searches of the section on open classes
 Section "Flux quantisation and size" (version 1.1):
  quant_o5o7.py        O5/O7: constants and bounds in interval arithmetic, cone-point signatures, the examples
  quant_identities.py  exact arithmetic: invariant cohomology, H=dB, the Page forms, the Killing form; interval numbers for O6/O6 at v=1.029
  quant_family.py      O6/O6, floating point: the family followed to both ends, the bounds, the list of integers for surface groups
  quant_check_o5o7.py  second program for O5/O7, written separately: coupling from Stokes and from volumes, sizes for products of triangle groups
  quant_check_o6o6.py  second program for O6/O6, written separately: own equations, own continuation, the 19 solutions

Commands and expected last lines
  python3 hand_check.py                 RESULT largest difference 6.8e-09
  python3 cert.py m57                   RESULT m57 certified zero: True, both O-plane charges positive in the box: True
  python3 cert.py s66                   RESULT s66 certified zero: True, both O-plane charges positive in the box: True
  python3 cert_c.py                     RESULT s66 certified zero: True , both charges positive: True      (the same line for m57 above it)
  python3 check_points_c.py             RESULT s66 largest residual of all equations below 1e-55: True     (the same line for m57 above it)
  python3 validate_c.py paper.txt       RESULT solutions 54 with rel residual > 5e-5: []
  python3 potential_check.py            RESULT done; the control (one number changed by 1%) must show a gradient above 0.01
  python3 second_variation.py m57 s66   RESULT done     (smallest mass^2/V: -3.833 for m57, -3.772 for s66)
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

What the programs do not do: the case distinctions, the parity arguments and the inequalities of the no-go proofs, the group theory of
the lattice section, and the proofs of Propositions 7 to 9 are done by hand in the paper.
