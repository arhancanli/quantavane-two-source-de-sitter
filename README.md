# De Sitter solutions of the smeared type II equations with two intersecting sets of O-planes

**Arhan Canli** (Quantavane). Preprint, December 2026, version 1.2: [`paper/main.pdf`](paper/main.pdf). The counterexample is proved in Lean 4. Not peer reviewed.

Can string theory give a universe that expands in an accelerated way already at the classical level? Andriot, Horer and Marconnet conjectured
([arXiv 2201.04152](https://arxiv.org/abs/2201.04152), Conjecture 4) that this never happens with only two intersecting families of orientifold planes and D-branes.

**Result.** The equations of their ansatz (smeared sources, constant fluxes, a compact quotient of a six-dimensional Lie group) have solutions with positive cosmological constant and exactly two source sets, both with positive O-plane charge:

1. O5-planes along 12 with O7-planes along 2456: one point, which solves a short system you can check with a calculator (Section 3 of the paper).
2. O6-planes along 123 with O6-planes along 145: a one-parameter family.

For two sets of O5-planes, and for O4- with O6-planes, there is a proof that no such solution exists. Five classes with one set of O-planes and one set of D-branes stay open.

**Which spaces are allowed matters.** Both solutions have the Lie algebra sl(2,R)+sl(2,R). Recent papers on this ansatz ([2204.05327](https://arxiv.org/abs/2204.05327), Table 1; [2603.25797](https://arxiv.org/abs/2603.25797), p. 100; [2101.06251](https://arxiv.org/abs/2101.06251), p. 23)
say that sl(2,R) gives no compact manifold. This needs a correction: SL(2,R) has cocompact lattices (Borel 1963). The paper writes one down, from the reflection group of a right-angled hyperbolic pentagon, that both orientifold involutions preserve.
With such quotients admitted, the conjecture is false as a statement about the smeared equations.

**What this is not.** Both solutions are unstable, and generic leaves of some source planes are not closed. This is not a controlled string vacuum.

**Flux quantisation and size (Section 9, new in version 1.1).** With quantised fluxes and the actual O-planes, small string coupling and large size do not go together on the quotients we can treat (l_s is the string length, Lambda the cosmological constant):

- O5/O7: g_s = 13.7701/n with an integer n between 1 and 24 on products of surface groups, so g_s >= 0.57. On every lattice g_s >= 0.08, and g_s <= 0.1 forces Lambda^(-1/2) <= 4.21 l_s. Proved.
- O6/O6 on Gamma_0 x Gamma_0: Lambda^(-1/2) <= 3.35 g_s l_s at the certified point (proved) and <= 4.30 g_s l_s along the family we followed (numerical). For surface groups the smeared charge is not cohomologous to the charge of the actual O6-planes (proved).
- Irreducible lattices are open for O6/O6. K-theory, twisted sectors, corrections and backreaction were not checked.

**What was known.** De Sitter points on so(2,2) with four intersecting O6 directions were found numerically by Danielsson et al. ([1103.4858](https://arxiv.org/abs/1103.4858)). New for O6/O6, to our knowledge: the charges of two of the four directions vanish, with an existence proof and a compact quotient. For O5/O7 we found no earlier example.
The search is described in the paper. If you know an earlier source, please open an issue and it will be credited.

## The counterexample is checked by Lean
`QGdSEx.exists_deSitter_O5_O7` in `lean/QGdSExMain.lean` proves in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms: the smeared equations in four dimensions have a solution with cosmological constant 1 whose sources are exactly two sets, O5-planes along 12 and O7-planes along 2456, both with positive charge.
[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-two-source-de-sitter/actions/workflows/lean.yml) builds it from the sources on a GitHub machine and replays it through Lean's kernel. What Lean cannot check is whether the definitions say what they should: see `Config`, `Core` and `IsSolution` in
`lean/QGdSDef.lean`. They are the ones used for the no-go theorems in [quantavane-classical-de-sitter](https://github.com/arhancanli/quantavane-classical-de-sitter). Not in Lean: the compact quotient, the O6/O6 family, the two no-go theorems and Section 9.

## Check it
Python 3; `pip install numpy mpmath python-flint`.
```sh
cd programs
python3 hand_check.py           # the twelve equations of the O5/O7 point, plain arithmetic
python3 cert.py m57             # interval existence test for O5/O7; for O6/O6: cert.py s66
python3 cert_c.py               # both again, with separately written equations
python3 potential_check.py      # the potential and its gradient in all directions
python3 lattice_check.py        # the lattice and the two involutions
python3 check_nogo.py A         # the no-go theorems; second program: check_nogo.py B
python3 quant_o5o7.py           # flux quantisation and size, O5/O7; second program: quant_check_o5o7.py
python3 quant_family.py         # flux quantisation and size, O6/O6; second program: quant_check_o6o6.py
```
`programs/README.txt` lists all commands and the last line each one must print. Each runs in seconds.

The companion paper on one source set is [quantavane-classical-de-sitter](https://github.com/arhancanli/quantavane-classical-de-sitter).

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
