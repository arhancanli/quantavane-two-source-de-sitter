# De Sitter solutions of the smeared type II equations with two intersecting source sets

**Arhan Canli** (Quantavane). Preprint, December 2026, version 3.4: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

Can string theory give a universe that expands in an accelerated way already at the classical level? Andriot, Horer and Marconnet conjectured
([arXiv 2201.04152](https://arxiv.org/abs/2201.04152), Conjecture 4) that this never happens with only two intersecting families of orientifold planes and D-branes.

**Result.** The ten-dimensional type II supergravity equations with smeared sources, as in arXiv:2201.04152, have de Sitter solutions on compact six-dimensional quotients of Lie groups whose only sources are one set of O-planes and one set of D-branes.
There are four cases: O6/D6, O4/D6 (on a quotient diffeomorphic to T^6), O5/D5 and O5/D7. Existence is proved with interval arithmetic and in Lean 4; for O4/D6, O5/D5 and O5/D7 the points in Lean are others with the same sources. This contradicts Conjecture 4 of that paper within its own ansatz. The solutions are unstable, and they are not controlled string backgrounds (see below).

**The easiest one to state: O6-planes and D6-branes.** Massive type IIA with F4 = F6 = 0. The cosmological constant is 1. The ten numbers are

```
r  = -1/2 (exact)       s  =  0.030074021755    A  =  7.337093610798    C = 3.006427081480
F0 =  6.750789511017    p1 =  3.073823905144    p3 =  3.048757138648
h  = -4.838245791621    k  = -4.020099753372    m  =  0.040832920925
```

The brackets of the Lie algebra sl(2,R) + sl(2,R), in an orthonormal frame, are

```
[e5,e6] = A e1      [e6,e4] = A e2      [e4,e5] = C e3
[e1,e6] = r A e5    [e6,e2] = r A e4    [e2,e1] = r C e3    [e5,e1] = [e2,e4] = s C e6
[e4,e3] = s A e5    [e3,e5] = s A e4    [e3,e2] = s A e1    [e1,e3] = s A e2
```

and the fluxes are F0, F2 = -p1 (e14 + e25) - p3 e36, H = h e456 + k e126 + m (e234 - e135). With

```
t = 2 A p1 + C p3 - F0 h = 86.933712        T = 2 r A p1 - r C p3 - F0 k = 9.168847
```

all equations are the nine lines

```
t - T = 4 + F0^2 + 2 p1^2 + p3^2            h^2 + k^2 + 2 m^2 = F0^2 - 6
C^2 (1+r^2) = 2 + 2 m^2 + p3^2              A^2 (1+r)^2 = s^2 C^2 + 4 + m^2 + p1^2
s^2 C^2 + 2 s A C (1-r) + m^2 = 2           4 s A C (1+r) + (2 A^2 + C^2)(1-r^2) = k^2 - h^2 + t + T
A (h + r k) = -F0 p1                        C (h - r k) + 2 s C m = -F0 p3                m F0 = s C p3
```

The sources are O6-planes along e1, e2, e3 with tension parameter t > 0 and D6-branes along e3, e4, e5 with tension parameter -T < 0. The RR charge of the D6-branes has the same sign in homology as that of the O6-plane; the flux F0 H cancels both. The compact space is the product of two unit tangent bundles of a surface of genus 5. The O6 involution exchanges the two factors, and there is exactly one O6-plane.
`programs/hand6.py` checks the nine lines with plain arithmetic. There is one such solution for every r between -0.999 and -0.001, continuous in r (proved in ball arithmetic). All details are in Section 3 of the paper. The solution with r = -1/2 is proved to exist in Lean 4, with its Lie algebra.

**On a six-torus: O4-planes and D6-branes.** This solution needs no lattice in a semisimple group. The space is diffeomorphic to a six-torus, with a metric that is not flat and coordinates (y1, y2, y3, y4, x, y6). With al = 16.806, nu = -2.779, c = 4.396, om = sqrt(-al nu) and th = om x the metric is the sum of the squares of

```
e1 = cos(th) dy1 + (nu/om) sin(th) dy4      e2 = dy2 + (c/nu)(e1 - dy1)      e3 = dy3
e4 = (al/om) sin(th) dy1 + cos(th) dy4      e5 = dx                          e6 = dy6
```

The y_i have any periods, x has period 2 pi/om.

The sources are O4-planes along e4 and D6-branes along e1, e2, e3. The solution consists of 24 numbers that solve 24 equations. Section 4 of the paper prints all of them, and a calculator is enough to check them. T-duality gives the solutions with O5/D5 and O5/D7.

**A sparser one.** A second member of the same family consists of 22 numbers that solve 22 quadratic equations, with nothing left over. They are printed at the end of Section 4 (t4 = 379.892, t6 = -29.375), and this is the O4/D6 solution that is proved to exist in Lean 4.

**Two sets of O-planes.** There are also solutions with O5-planes along 12 and O7-planes along 2456 (proved to exist in Lean 4), and a one-parameter family with O6-planes along 123 and 145. They live on compact quotients of PSL(2,R) x PSL(2,R).
Recent papers on this ansatz ([2204.05327](https://arxiv.org/abs/2204.05327), Table 1; [2603.25797](https://arxiv.org/abs/2603.25797), p. 100; [2101.06251](https://arxiv.org/abs/2101.06251), p. 23) say that sl(2,R) gives no compact manifold.
This needs a correction: SL(2,R) has cocompact lattices (Borel 1963). The paper writes one down that the orientifold involutions preserve. The O6/D6 solution uses it too. The torus solution does not need any of this.

**No solution.** For two sets of O5-planes, and for O4- with O6-planes, there is a proof that no de Sitter solution exists.

**Not decided.** O6-planes with D4-branes. This is the only class with two sets for which we have neither a solution nor a proof that there is none. There are partial results (Sections 16 and 17 of the paper). T > 0 is the charge of the D4-branes.

- Structure (proved by hand): in every solution with Lambda >= 0 the Lie algebra is given by a symmetric 3x3 matrix Q, and tr Q < 0. Nilpotent algebras are excluded.
- Rank of Q at most one: no de Sitter solution. This is computer-assisted: exact algebra reduces the problem to 15 numbers and 18 relations, bounds are found by hand, and two separately written programs with interval arithmetic show that nothing is left.
- Rank three, with the direction of the D4-branes as an axis of rotation of algebra and metric: no solution with Lambda >= 0 (proved by hand).
- Rank two, if the direction of the D4-branes is an eigenvector of Q and of the matrix of the metric: no de Sitter solution. This is computer-assisted: bounds by hand put every solution into a bounded box in 11 letters, and two separately written programs with interval arithmetic show that the box is empty.
- Open: the rest of rank two, and rank three without the symmetry above. Random searches there found nothing (numerical). Our earlier search missed four classes, so this proves nothing.
- Nothing of this is in Lean.

**Correction.** Versions 1.0 to 1.2 said that all five classes with one set of O-planes and one set of D-branes stay open, and reported a random search that found nothing in them. Versions 2.0 to 2.3 gave solutions for three of them and said that O6/D6 and O6/D4 stay open.
O6/D6 has solutions too, the one above. So the search had missed four classes: for O4/D6 nearly all starts end in minima with ad(e4) = 0, where no solution can be; for O6/D6 we did not analyse the minima. Section 11 of the paper has the details. The theorems of the earlier versions are not affected.
In version 3.0 the numbers of the sections from 3 on and of the propositions from 6 on are larger by one than in version 2.3.

**What is new in version 3.4.** Only references: the conjecture for one source set is now proved in this ansatz for every p in the [companion paper](https://github.com/arhancanli/quantavane-classical-de-sitter), version 2.0. No theorem and no number changes.

**What is new in version 3.3.** The three known families of solutions with O4-planes and D6-branes are now proved, not only sampled (end of Section 18, Proposition 36 and Theorem 37).

- In units with Lambda = 1 let a be the length of [e4, e5]. Each family is one connected curve, defined for all a^2 between 8 and infinity, up to two angles. For this form of the algebra a^2 > 8 holds at every solution, so the curves cover the whole possible range.
- Every solution on the three curves has a tachyon: mass^2 <= -(12 - a^2)/3 V for a^2 <= 10 (by hand), and mass^2 below -2.82 V, -2.89 V and -2.97 V on the first, second and third curve for a^2 >= 10.
- This is computer-assisted. Two programs that share no code prove it with interval arithmetic (`programs/o4d6_curves`). By hand: t_4 >= 4 + 16/(a^2 - 8), so t_4 goes to infinity at the lower end.
- The reduced system of 21 equations is now compared with all ten-dimensional equations for every a at once, exactly. In version 3.2 this was done at four values of a.
- Still open: whether there are only three families, and solutions for which ad(e4) has rank two (det M not zero in the paper). So it is not proved that every O4/D6 solution is unstable. For O6-planes with D4-branes nothing has changed.
- All numbers of sections, theorems and propositions are the same as in version 3.2.

**What was new in version 3.2.**

- Section 17: O6-planes with D4-branes, rank two, one sector (Theorem 25).
- Section 18: O4-planes with D6-branes. A sum rule for every solution (Theorem 31): with S the symmetric part of ad(e4), |S|^2 = 4 Lambda plus two squares, so |S|^2 > 4 Lambda, and |S|^2 < 6 Lambda implies a tachyon. A criterion for instability when ad(e4) has rank one (Theorem 33). A new solution, proved to exist and to be unstable (Theorem 34); it lies on a third surface.
- Correction: up to version 3.1 we said that the O4/D6 solutions we found form two surfaces. There are at least three; we had missed one.
- The numbers of the earlier theorems and propositions do not change. The sections after Section 16 have new numbers.

**What was new in version 3.1.** Section 15: every solution of the nine printed O6/D6 equations on sl(2,R) + sl(2,R) is unstable, from the Killing form (Theorem 20, Corollary 21). Section 16: the partial results on O6-planes with D4-branes described above (Theorems 22, 23 and 24), with the programs in `programs/o6d4`. The numbers of the earlier theorems and propositions do not change; the last sections have new numbers.

**What this is not.** This is a statement about the smeared supergravity equations, not a controlled string vacuum.

- O6/D6: the sources are smeared. The solution is unstable: a mass eigenvalue lies below -3.95 V at r = -1/2, and below -0.31 V on the whole curve (M_p = 1, proved in ball arithmetic). Every solution of the nine printed equations on sl(2,R) + sl(2,R) is unstable, with mass^2 <= -2(1-r) s A C, from the Killing form of the Lie algebra (Section 15; the direction in field space is from Andriot, arXiv:2101.06251, and a related formula from Andriot, Horer and Marconnet, arXiv:2204.05327; that the sign of such traces may prove instability is suggested in arXiv:2603.25797). Small string coupling and large size exclude each other: g_s <= 0.1 forces Lambda^(-1/2) < 2.68 l_s on every quotient by a reducible lattice (Section 3 of the paper). Quantisation of all fluxes and dual frames are not studied. Almost no leaf of the D6-branes is closed; one closed leaf is given in the paper.
- O4/D6, O5/D5, O5/D7: all three are unstable, with a mass eigenvalue below -3.36 V (M_p = 1, proved in ball arithmetic; for the second O4/D6 member the instability is numerical). The O4/D6 solutions that we know form three surfaces with two parameters each: a curve over all a^2 > 8 (Lambda = 1), times an angle. Every solution on them is unstable (Theorem 37, computer-assisted, two programs). Not proved: that every O4/D6 solution is unstable, and that there are no other surfaces. See Sections 13 and 18.
- O4/D6, coupling and size: on every compact quotient with the O4 involution, quantisation of H gives g_s >= 0.555 l/(2 pi l_s) for the length l of a closed curve (proved at the first point). So small string coupling and large size exclude each other in the type IIA frame. The same holds for O5/D5 and O5/D7 on the T-dual quotients in their own frames.
- O4/D6 in other duality frames (Section 14): on the torus, T-duality and S-duality lead to a type IIB frame in which small coupling, large radii and integers for the fluxes go together. The example has n_1 = 20, coupling between 0.0190 and 0.0298, every closed loop longer than 9.3 (2 pi l_s) (numerical, two programs).
  But the smearing fails there: no solution with localised O4-planes on this torus has a metric, a dilaton and an F_4 that are all close to the smeared ones near the planes, whatever the integers are (proved). This is about the ten-dimensional fields, not about four-dimensional quantities. So control is not shown in any frame, and the solution is unstable in every frame.
  Open: a solution with localised O-planes in the S-dual frame, an interval proof of the integers, and integers for the quotients with angle pi.
- O4/D6, O5/D5, O5/D7: string corrections, K-theory and twisted sectors are not checked, and RR fluxes are quantised in the example above only. The D-branes would have to sit on special leaves; in the torus solution these are the leaves at special values of x, and the total homology class of the D6 charge is zero.
- O5/O7, O6/O6: both have a tachyon (numerical), and generic leaves of some source planes are not closed. With quantised fluxes and the actual O-planes, small string coupling and large size do not go together on the quotients we can treat (Section 12; l_s is the string length, Lambda the cosmological constant).
  O5/O7: g_s >= 0.57 on products of surface groups and g_s >= 0.08 on every lattice, and g_s <= 0.1 forces Lambda^(-1/2) <= 4.21 l_s (proved).
  O6/O6 on Gamma_0 x Gamma_0: Lambda^(-1/2) <= 3.35 g_s l_s at the certified point (proved) and <= 4.30 g_s l_s along the family we followed (numerical). Irreducible lattices are open for O6/O6.

**What was known.** Andriot, Goi, Minasian and Petrini ([1003.3774](https://arxiv.org/abs/1003.3774)) found a de Sitter solution with two sets of O6-planes and D6-branes on another solvmanifold, with a more general source action. The authors argue that it also solves the equations of the standard source action; as we read it, its source terms are not those used here.
De Sitter points on so(2,2) with four intersecting O6 directions were found numerically by Danielsson et al. ([1103.4858](https://arxiv.org/abs/1103.4858)). Their model contains the algebra and all flux components of the O6/D6 solution; the paper prints no point and no charges on so(2,2). The four printed solutions of the class s_6666^+ in [2201.04152](https://arxiv.org/abs/2201.04152) have the same type of fields, on other algebras, with all four charges non-zero.
New in the O6/D6 solution is that only two source sets are left, the existence proof, the curve and the compact quotient. We found no earlier example of the solutions above. The search is described in the paper; the database of [2403.07065](https://arxiv.org/abs/2403.07065) was not opened.
If you know an earlier source, please open an issue and it will be credited.

## What is checked by Lean
Seven statements are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms. Five say that a solution with cosmological constant 1 exists whose sources are exactly the two sets; two say that no solution with positive cosmological constant exists.

| Sources | Result | Lean name |
|---|---|---|
| O6-planes along 123, D6-branes along 345 | exists | `QGdSs6.exists_deSitter_O6_D6`; with its Lie algebra: `QGdSs6.exists_deSitter_O6_D6_sl2` |
| O4-planes along 4, D6-branes along 123 | exists | `QGdSTo.exists_deSitter_O4_D6` |
| O5-planes along 34, D5-branes along 12 | exists | `QGdSTw.exists_deSitter_O5_D5` |
| O5-planes along 46, D7-branes along 1236 | exists | `QGdSTw.exists_deSitter_O5_D7` |
| O5-planes along 12, O7-planes along 2456 | exists | `QGdSEx.exists_deSitter_O5_O7` |
| O5-planes along 12 and along 34, charges of any sign | impossible | `QGdS.no_deSitter_O5_O5` |
| O4-planes along 4, O6-planes along 123, charges of any sign | impossible | `QGdS.no_deSitter_O4_O6` |

The Lean files count directions from 0. The O6/D6 solution is the one printed above. The O4/D6 solution is the second member of the family in Section 4 of the paper; the O5/D5 and O5/D7 solutions in Lean are other points than the ones in Section 5 of the paper.

[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-two-source-de-sitter/actions/workflows/lean.yml) builds everything from the sources on a GitHub machine and replays it through Lean's kernel. What Lean cannot check is whether the definitions say what they should: see `Config`, `Core` and `IsSolution` in
`lean/QGdSDef.lean`. They are the ones used for the no-go theorems in [quantavane-classical-de-sitter](https://github.com/arhancanli/quantavane-classical-de-sitter). Not in Lean: the curve of O6/D6 solutions, which Lie algebras the other solutions have, the compact quotients, uniqueness, the first O4/D6 point and its T-duals (interval arithmetic), the O6/O6 family, the list of possible pairs in Section 2, and Sections 10 to 18.

## Check it
Python 3; `pip install numpy mpmath python-flint`.
```sh
cd programs
python3 hand6.py                # O6/D6: the nine equations, plain arithmetic
python3 cert6.py                # O6/D6: the nine equations are the whole system (exact), and the interval existence test
python3 check6.py               # O6/D6: second program, written separately, standard library only
python3 curvecert.py -999/1000 -1/1000 300   # O6/D6: the curve of solutions and its instability, ball arithmetic
python3 tach.py                 # O6/D6: the bound for the tachyon at r = -1/2
python3 torus_hand_check.py     # the 24 equations of the torus solution, plain arithmetic
python3 torus_sparse_point.py   # the second member: 22 equations, compared exactly with the ones in the Lean file
python3 torus_printed_system.py # the same equations: complete over the rationals, and the interval existence test
python3 torus_coframe.py        # the metric on the six-torus, the O4 involution, the D6 leaves
python3 torus_dual.py A         # O5/D5 and O5/D7: the dual systems are equivalent, exact; second program: torus_dual.py B
python3 torus_second_cert.py    # existence test with a second, separately written program
python3 torus_potential.py      # the four-dimensional potential from scratch, its gradient, and a control
python3 torus_tachyon_cert.py   # instability of the three solutions, ball arithmetic
python3 torus_coupling.py       # the bound on the string coupling, and the count of the O4-planes on random lattices
python3 torus_dual_frame_integers.py   # Section 14: the example with integers; second program: torus_dual_frame_check.py
python3 torus_dual_frame_constants.py  # Section 14: the constants, ball arithmetic
python3 torus_dual_frame_exclusion.py  # Section 14: the frames without parametric control; second program: torus_dual_frame_exclusion_check.py
python3 torus_family.py         # the family of O4/D6 solutions and its smallest masses, floating point
python3 second_variation.py m57 s66 m4 s6   # mass matrices at the four kinds of points, floating point
python3 hand_check.py           # the twelve equations of the O5/O7 point, plain arithmetic
python3 cert.py m57             # interval existence test for O5/O7; for O6/O6: cert.py s66
python3 cert_c.py               # both again, with separately written equations
python3 lattice_check.py        # the lattice in PSL(2,R) x PSL(2,R) and the two involutions
python3 check_nogo.py A         # the no-go theorems; second program: check_nogo.py B
python3 quant_o5o7.py           # flux quantisation and size, O5/O7; second program: quant_check_o5o7.py
python3 quant_family.py         # flux quantisation and size, O6/O6; second program: quant_check_o6o6.py
python3 o6d4/structure.py       # Section 16, O6-planes with D4-branes: the structure theorem, exact at random points
python3 o6d4/sector.py          # Section 16: the symmetric sector of rank three, exact identities, and a control
python3 o6d4/reduction.py       # Section 16, rank one: the reduction to 15 numbers, exact
python3 o6d4/relations.py       # Section 16, rank one: the 18 relations and the identities of the bounds, exact
python3 o6d4/constraints.py     # Section 16, rank one: every line that the search uses, exact
python3 o4d6_sum_rule.py        # Section 18, O4/D6: the sum rule, exact identities between polynomials
python3 o4d6_tilt.py            # Section 18: the second derivatives in the tilted directions, exact
python3 o4d6_normal_form.py     # Section 18: the 21 equations against all ten-dimensional equations, exact at four values of a
python3 o4d6_third.py           # Section 18: the solution on the third surface: complete over the rationals, existence test, instability
python3 o4d6_curves/exact.py    # Section 18, Theorem 37: the reduced equations against all ten-dimensional equations, exact, for every a at once
python3 o4d6_curves/first.py 1  # Theorem 37: the first curve over all a^2 > 8 and its tachyon, first program; also 2 and 3, and "controls"
python3 o4d6_curves/second.py 1 # Theorem 37: the same with the second program; also 2 and 3, "exact" and "controls"
python3 o6d4/rank2_system.py    # Section 17, rank two: the system of the search, exact
python3 o6d4/rank2_bounds.py    # Section 17: the constants of the bounds by hand
python3 o6d4/rank2_box.py first ++   # Section 17: the search with interval arithmetic, first program; also +- and -+, and the same for "second" (needs clang++)
python3 o6d4/rank2_controls.py  # Section 17: the controls of both programs with known points
python3 o6d4/search.py first    # Section 16, rank one: the search with interval arithmetic; second program: search.py second (needs clang++)
```
`programs/README.txt` lists all commands and the last line each one must print. Each runs in seconds to about a minute, except the searches with interval arithmetic in `o6d4`, which take from some minutes to more than a quarter of an hour, depending on the processor, and `o4d6_curves/second.py controls`, which takes some minutes.

The companion paper on one source set is [quantavane-classical-de-sitter](https://github.com/arhancanli/quantavane-classical-de-sitter).

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
