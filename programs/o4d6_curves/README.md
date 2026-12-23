# The three curves of O4/D6 solutions (Theorem 37)

Two programs that share no code. Each proves, for each of three families: there is one curve of de Sitter solutions with O4-planes along e4 and D6-branes along e1, e2, e3, defined for all a^2 in (8, infinity), where a is the length of [e4, e5] and Lambda = 1; and every solution on it has a tachyon.
Needs Python 3 with `numpy` and `python-flint`. Every command prints its result in a last line that starts with `RESULT`; all entries in it must be `True`.

```sh
python3 exact.py             # the 21 equations of the paper = all ten-dimensional equations, exact, for every a at once
python3 table.py             # the exact table of second derivatives that first.py uses
python3 first.py 1           # first program, first family; also 2 and 3     (seconds)
python3 first.py controls    # three controls for each family                (under a minute)
python3 second.py exact      # second program: its equations and four exact identities
python3 second.py 1          # second program, first family; also 2 and 3    (10 to 60 seconds)
python3 second.py controls   # three controls for each family                (some minutes)
```

| | first.py | second.py |
|---|---|---|
| Equations | the 21 equations (38) of Section 18; `exact.py` proves that they are complete | V = 1, V' = 0 for 33 scalars, Bianchi and Jacobi identities; 22 independent ones are selected by exact elimination |
| Unknowns | rescaled numbers in two charts, parameter a^2 - 8 for a^2 <= 10 and 1/a^2 for a^2 >= 10; both charts contain their end point | the numbers of the solution with parameter a for 8.0156 <= a^2 <= 3600; own charts near the two ends |
| Test | contraction around a linear path, uniform on each interval | radii polynomial around a path of degree 12 |
| Arithmetic | double precision with explicit bounds for every rounding error | ball arithmetic (Arb), 212 bits |
| Second derivatives of V | exact table from the potential in `../o4d6_lib.py` | own code: group action on the fluxes |

Both use the same two gauge conditions and the same powers of the parameter at the two ends. These only choose coordinates.
`charts.py` has the exact equations and charts for `first.py`, `first_start.json` the starting points (floating point; the proof does not depend on them).

Lines before the last one show details: number of intervals, bounds on parts of the range, `JUNCTION` or `joined` with the distance and the radius of uniqueness.
|C|^2/t4 (in the output of `second.py` also h^2/t4) is H_236^2/t_4. The bounds for mass^2 in the last line are those of the paper; each program also prints its own, which can be a little stronger.

What the programs do not prove: that there are no other families, and anything about solutions for which ad(e4) has rank two.
The bound mass^2 <= -(12 - a^2)/3 V for a^2 <= 10 and t_4 >= 4 + 16/(a^2 - 8) are proved by hand in the paper; `second.py exact` checks the identities behind them.
