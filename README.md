# Interval tests, further rounds
Boxes of a bisection tree in four variables are closed by stored records; a second, separate program decides.
- `programs/cover5.py`, `rest80.py` with `scover.py`, `ecover.py`, `fullcert.py`, `certificate.py`: find records (floating point). `rest80.py` treats only the boxes that are missing after the earlier run and takes the largest box first.
- `programs/check5.py`: tests every record again in ball arithmetic and exact fractions and tests whether the boxes fill the region. Boxes in the regions M, L, T, U are closed by a comparison of their corners.
- Regions T, U: switched on by `REGS` in check5.py and rest80.py (the test compares the two).
- `programs/tensors.py`, `check_cover.py`, `cross5.py`: comparisons between the tables of the programs, damaged records. `probe80.py`: search at single points, decides nothing.
**Only the RESULT lines of `check5.py cover` count: COMPLETE or NOT COMPLETE.** Both covering jobs end with exit code 1 if one box is missing. Controls: one record removed (one box more must be missing); regions T and U switched off (`check5.py off`: more boxes must be missing, and every additional one must lie in a region; missing records or a program that stops with an error do not count as passed). A line with region T alone shows how many boxes rest on region U.
The two coverings are X1 <= 2 and 2 <= X1 <= 4; they share the wall X1 = 2. `same.py`: the functions that test single records are those of the earlier run, so its marks `valid` may be used.
Order: `test`; `probe`; for each region three times `plan` and `rest` (8 and 11 shares at a time, 65 minutes of search each, below 90 minutes); `covering_small`, `covering_large`. The jobs `rest` end with 0 also if boxes stay open; those go to the next round.
