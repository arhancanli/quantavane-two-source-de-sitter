# Charged static black holes with a cosmological constant: checks
Python 3 standard library only.
- `python3 check_exact.py [seed]`: exact rational check of every identity and finite inequality.
- `python3 check_static.py small`: 302 holes, floating point, independent of the proofs. `python3 check_static.py full 600 0.06` and `... full 1200 0.03`: about 2,600 holes at two step sizes.
Expected last lines: `RESULT ALL CHECKS PASSED`, `RESULT ALL AS PREDICTED`.
