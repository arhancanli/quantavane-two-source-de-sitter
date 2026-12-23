# Second program (independent of certA.py, charts.py, exact.py, hess.py)

One file, `second.py`; needs Python 3.10+, numpy, python-flint (`pip install numpy python-flint`). No other files, no paths.
Run everything: `bash run_all.sh` (4 cores; estimate from timed pieces: under 5 minutes, families 1 and 2 about 10 s each, family 3 under a minute, limits are built in).
Single runs: `python3 -I second.py exact`, `python3 -I second.py FAMILY [none|const|family|random] [low|high|both] [CPU SECONDS PER MARCH]`.

## What it does
1. Builds the potential V of the 33 scalars from the action of the field-space group on (f,H,F2,F4); all numbers are dyadic and exact.
2. Equations: V=1, dV/d(field)=0 for 33 fields, Bianchi and Jacobi identities, as quadratic polynomials in 25 flux numbers; exact elimination leaves 22.
3. Main range a^2 from 8.0156 to 3600 in the flux numbers themselves: polynomial path of degree 12 per interval and a radii-polynomial test in ball arithmetic (212 bits): existence and uniqueness for every a in the interval.
   Neighbouring intervals overlap; at a common a the solution of one lies in the uniqueness box of the next.
4. End charts with a^2=8+t^2 for a^2<=8.0625 and a=1/t for a>=32, tubes contain t=0. The exponents of t are data (the same chart choice as in the claim); substitution, row operations and test are this program's own.
5. Per interval that meets a^2>=10 one fixed rational direction z with V''(z,z)<0 for all solutions in it. For a^2<=10 the exact identity V''(3u)=8(a^2-12) from `exact`.
Only data: three approximate solutions at a=5.0625 (12 digits, starting points) and the exponents.

## Expected output
`exact`: rank 34 polynomials, 22 independent; consequences True True True; control 22 and 23; direction u True, True, control False; Theorem B True, True, control False.
Families 1, 2, 3: `RESULT SECOND family F control none: one curve over a^2 in [8.01562,3600]: True; both end charts complete and joined, so all a^2 in (8,oo): True; ... tachyon mass^2 <= (negative number) V for a^2>=10: True`.
Four lines `complete True` and three lines `joined ... True` per family. h^2/t4 inside about [0,0.07], [0.59,0.69], [0.29,0.37]: pairwise disjoint. Family 1 also prints the difference to the printed solution at a^2=27.05 (about 1e-13).
Number of intervals: about 200 for families 1 and 2, about 1000 for family 3. The mass bounds need not equal those of program A (other intervals, other directions); they should lie between -2 and -3.
Controls: `const` (V=63/64 in the lower half only) and `family` (lower half of the next family): `the two halves joined ...: False`. `random` (random directions): `tachyon ...: False` with a positive number.
If a march says `complete False`, that part is not proved; raise the last argument or read where it stopped.
