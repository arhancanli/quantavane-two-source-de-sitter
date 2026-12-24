# Interval tests 83
Programs that check a finite list of inequalities for a system of five ordinary differential equations, with outward rounded interval arithmetic. They are tests: nothing is stated here beyond the printed boxes and inequalities, which are written out at the head of `programs/zone3.cpp`. Every job ends with one line `RESULT job ...` and with exit code 1 if anything is open.

- `zone3.cpp` (C++17, no libraries): validated Taylor integration from given boxes. `./zone3 low|mid|high PART PARTS` treats every PARTS-th cell of its kind and prints one line `CELL kind number q0 q1 A W OK` for the box q0 <= q <= q1, |a| <= A, |b| <= W; `./zone3 box KIND q0 q1 DEPTH` treats one box; `./zone3 control` tries boxes and constants that must stay open; `./zone3 point q` prints all steps of one solution.
- `mkpoly.py`, `throat.py`, `fit.json` (numpy): the two polynomials V, W as interval constants (`poly.h`).
- `point.py`: compares the steps of one solution with an own integration in double precision and with own formulas for the inequalities; the same comparison with a changed equation must fail.
- `complete.py`: last job. Checks without any tolerance that the cells of all parts join from q = 0.32 to q = 1, that no box is open and that the widths are the full ones. `complete.py control` rejects lists with one fault.
- `ci.sh`: the commands of all jobs. 20 machines at the same time (low 8, mid 4, high 7, test 1), then the last job; limit 60 minutes for each.
