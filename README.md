Checks for quadratic systems and critical points of an invariant quartic-type potential attached to the 351-dimensional representation of E6(6). Only numpy is needed.
- exact_all.py: solution families of the quadratic system on the subspaces fixed by an sl2, rational arithmetic (summary must end with ALL OK).
- sl2enum.py, rig5.py, points5.py, linstep.py, solv3.py: exact integer or modular checks. tri5.py: the same representation built independently (floating point).
- run.py classes|crit|full SECONDS SEED: random searches (floating point); each prints lines starting with RESULT.
Expected in `classes`: kind "closed" only together with dim_g0 = rank_Killing = 15. Expected in `full`: the same. `crit` lists critical points on five orbits with the lowest mass.
