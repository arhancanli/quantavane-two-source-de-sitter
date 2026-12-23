# Two interval programs for one inequality

Let a1, a2, a3, a4 > 0 and let A, B be real. Put rho_ii = 1, rho_12 = rho_34 = -cos A, rho_13 = rho_24 = -cos B, rho_14 = rho_23 = cos(A+B), and

    h = sum over n in {-1,0,1}^4 of c(n) exp(-sum_ij n_i n_j a_i a_j rho_ij),   c(n) = (-1/2)^(number of n_i that are not 0).

**Statement that is checked.** h > 0 on the set

    a1 >= a2 >= a3 >= a4 > 0,  a3 <= 4,  a2 <= a3+a4+4.5,  a1 <= a2+a3+a4+8,  A >= 0,  B >= 0,  A+B <= pi.

Two smaller statements are checked by the same programs:
- three charges: the same sum with n_1 = 0 is at least 0.001 (1-exp(-a2^2))(1-exp(-a3^2))(1-exp(-a4^2)) for a2 >= a3 >= a4 > 0, a3 <= 4, a2 <= a3+a4+4.5;
- two variables: with Phi = exp(-x^2)(cosh 2bx - 1)/(exp(b^2)-1), Phi - exp(-x^2) <= 1/2 for 0 <= x <= 6, and Phi < 0.381 for 2.6 <= x <= 6, for 0 < b <= 2.
  (The second program does this for 0.48 <= b <= 2. For b <= 0.48 it follows by hand: Phi - exp(-x^2) is b^2/(1-exp(-b^2)) times an average of (2y^2-1)exp(-y^2)
  over |y-x| <= b, this function is at most 2 exp(-3/2), and it is decreasing for y >= sqrt(3/2).)

Outside this set the inequality has a proof by hand. That proof and the use of the inequality are not part of this folder.

## The programs
| | `programs/first.cpp` | `programs/second.cpp` |
|---|---|---|
| numbers | intervals in double precision, own code, C library for exp, sin, cos | balls of the library Arb (FLINT 3) |
| formula | four different closed forms of h, h/a4^2, h/(a3 a4)^2, h/(a1 a2 a3 a4)^2 | the plain sum, divided by a_i^2 for the last n of the four a_i, n = 0, ..., 4, with extra digits |
| choice on a box | the form of the box above first, then the others; one positive bound is enough | the same for n |
| bound on a box | second-order Taylor form with interval second derivatives | value, gradient and second derivatives at the centre; coefficient majorants for all higher orders |
| small a_i | power series | integral formula for second differences, average over cells |
| boxes | start grid 5 x 2.5 x 0.5 x 0.5 x (pi/4)^2, bisection | start grid 2.4 x 1.8 x 0.8 x 0.8 x 0.6284^2, bisection with another rule |

The two programs share no code. What `first.cpp` assumes about rounding is stated in its first lines.

Each program has a self test (sampled values against the bounds, the limit 15/4 of h/(a1 a2 a3 a4)^2 at equal angles), and a control: with the cosines multiplied by 1.25 the
inequality is false, and the program must say FAILED.

Every form (every n) is a valid lower bound on every box, so the choice has no influence on the correctness, only on the number of boxes. An earlier version chose the form by fixed
limits for the centre of the box. Its run did not finish: in a few start boxes with all four a_i small or moderate the fixed choice was bad and more than 10^7 boxes were needed for
one start box. Of 480 parts 440 were reported: 422 certified, 18 stopped at the time limit, none failed. With the free choice the estimate for the same start boxes is between 10^5 and 5 x 10^6, and they are
now cut into 64 start boxes each.

`programs/check_points.py` takes boxes from the bisection tree of each program, in turn for every form, and compares the bounds with values of h computed with 50 digits.

## How to run
`python3 programs/run_job.py first 0 1` needs only g++ and Python 3. `python3 programs/run_job.py second 0 1` needs also the package `libflint-dev` (Ubuntu 24.04). Then
`python3 programs/combine.py programs` prints a summary; its last line is `RESULT ALL PARTS OF BOTH PROGRAMS CERTIFIED` only if every part of both programs is certified with the
source files that are in this folder, every start box was finished, and both controls failed; otherwise it is `RESULT FAILED` and the exit code is 1.

Estimated size (random descents, before the full run): each program about 1 to 3 times 10^7 boxes, together a few core hours. The workflow splits the start boxes (10426 and 11305)
into 960 parts for each program and runs them in 8 + 8 jobs with 4 processes each. Every job may use 5 hours and 20 minutes; the estimate is well below one hour.

Status: work in progress. Not peer reviewed. Arhan Canli (Quantavane). Artificial intelligence was used for assistance.
