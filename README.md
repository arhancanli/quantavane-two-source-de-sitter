# Is a rotating black hole metric of the form g = f + v v with f flat and v timelike?

Numerical search at one point of the Kerr metric (mass 1, rotation a, coordinates r and x = cos theta). No symmetry of f or v is assumed unless SYM = 1. Needs Python 3 and numpy.

- `tower.py`: curvature tensor and its covariant derivatives (up to third order) at one point, for a metric given by Taylor coefficients. Kerr, and random metrics f + v v with known v.
- `frame.py`: the equations. Unknowns at a point: the direction u of v (3 numbers), nu = |v|^2, the vorticity vector W (3 numbers). Level 0 gives the symmetric part S of grad u; level 1 has
  rank 3 in (l, a) and leaves two conditions (F) on the seven unknowns; level 2 fixes l = D ln sqrt(1+nu) and the acceleration a; level 3 fixes the time derivatives and gives further conditions.
- `search.py MODE SYM SEED SECONDS [a r x]`: random starts, damped least squares. Modes: `kerr`, `true` (random metric that has a solution: control, it must be found), `bump` (altered metric: control, nothing expected).
- `jets.py MODE K SEED SECONDS [a]`: second program without any curvature formula: unknown Taylor polynomials of the flat coordinates (order K+1) and of v (order K). Mode `null` starts near a null v and must find
  the Kerr-Schild form.
- `selftest.py`: quick checks, under a minute.

How to read the output. Lines `RESULT` carry the counts. The frame equations exclude null v (nu = 0) and W = 0; a null solution shows up only as a run to the edge (large boost, nu to 0, counted separately).
`stage1_zeros` counts zeros of levels 0 to 2 only (with SYM = 0 these form a two-parameter family and are expected). `full_zeros_inside` counts candidates for a real solution.
For `jets.py` with K = 4 timelike zeros are expected: the obstruction needs one more derivative, so only K = 5 says something. A search without hits is evidence only as far as the control `true` is hit at the same settings. Nothing here is a proof.
