# Exact checks: mode stability of static vacuum black holes with a cosmological constant, all dimensions
Python 3 standard library only, exact rational arithmetic, no floating point in any test. Each program runs in about two seconds.

| program | what it checks |
|---|---|
| `check_einstein.py` | the metric perturbation rebuilt from the master equation solves the linearised Einstein equations (computed from the full metric, n = 2 to 10, K = 1, 0, -1); a wrong potential is caught |
| `check_identities.py` | every algebraic identity and polynomial certificate of the proof, symbolic in all parameters including the dimension |
| `check_direct.py` | independent: the printed potential V_S and the closed-form S, sign of V_S + f S' - S^2 at more than 10,000 exact points, n = 2 to 12; controls must fail |
| `check_boundary.py` | the formulas behind the boundary condition at infinity |
| `check_charged_flat.py` | charged holes without cosmological constant: printed potential V_S- and the closed-form S, identity and sign, n = 2 to 13, extremal case included |

Run `sh run_all.sh`. A seed can be given to `check_einstein.py` and `check_direct.py` as first argument.
