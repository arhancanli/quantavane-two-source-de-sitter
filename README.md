# Interval tests 78
Programs that check finite lists of inequalities for a system of ordinary differential equations, with exact rational or outward rounded interval arithmetic. They are tests: nothing is stated here beyond the printed inequalities. Every job prints one line that begins with RESULT and ends with exit code 1 if anything is open.

The two programs of `programs/uniqueness` in version 2.2 of the public repository, on the cells 11.11 <= rho <= 25 (`programs/ci.sh test | first PART PARTS | second PART PARTS`). The meaning of a certified cell is the one given there.
- `first.cpp`: C++17, no libraries. `./first control`, `./first cell 14 14.01`, `./first all PART PARTS`. `VB=1` prints the attempts for the strips.
- `second.py`: numpy only, other unknowns, own arithmetic. `python3 second.py control`, `python3 second.py cells FILE FIRST:LAST [part parts]` with the CELL lines of the first program.
- `identities.py`: exact rational check of the identities.
The cells have the end points 11.11, 11.12, ..., 25; neighbours share the same number.

Last job: `complete.py` compares the lists of cells of both programs exactly, checks that they cover the range without a gap, and reads their RESULT lines; everything that is missing is printed as LEFT.

Controls that must be rejected are part of the jobs test and complete.
