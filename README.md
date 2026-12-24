# Interval tests: a limit problem for static solutions of quadratic gravity
Programs that check finite lists of inequalities with exact rational or outward rounded interval arithmetic. The programs are grouped in four parts (algebra, tube, upper, zone); this branch runs the part `tube`, in which `tube_order.py` was changed after the first run (finer blocks, bounds that depend on R); the other three parts are unchanged. Each part ends with one line `RESULT part ... PASSED` or `RESULT part ... FAILED` and exit code 1 on failure.

- `check_id.py`, `identities2.py`: algebraic identities at random rational points (exact).
- `early.py`: bounds for solutions that leave a region close to the horizon (exact rational arithmetic).
- `throat.py`: an invariant tube and an invariant cone of a system of ordinary differential equations (interval arithmetic, numpy). `fit.json` holds the coefficients of the centre surface of the tube; it is a proposal, the program checks it.
- `tube_order.py`: inequalities in the tube under which the order of two solutions is preserved, with c = R (0.2359 + 0.4 R) and c3 = 0.1999 + 0.25 R; prints every minimum.
- `mkpoly.py`: writes the coefficients as interval constants for the C++ programs.
- `outer2.cpp` (mode `up`), `zone2.cpp`: validated integration (Taylor method with interval remainder) from the end of the tube outwards; `zone2` prints the interval of the parameter that it has covered.
- `ci.sh PART`: runs one part, with controls that must be rejected.

Requirements: Python 3.10 or later with numpy, a C++17 compiler.
