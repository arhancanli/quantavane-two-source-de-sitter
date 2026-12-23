# The critical point P355983403 of arXiv:2011.08542 and its Kaluza-Klein levels 0 to 5
V = -35.5983403 (non-supersymmetric, no continuous symmetry, all level 0 scalars above the bound). Two other critical points are close: P35598271 (V = -35.5982713, already below the bound at level 0) and P355983405 (supersymmetric, V = -2^(22/3) 7^(7/6)/(3 5^(5/3)) = -35.5983405122).
- sector.py: potential, gradient, Hessian on the 22 scalars invariant under two sign changes, in blocks.
- search.py MODE SEED SECONDS: Newton searches, near (from P35598271, along soft directions and by random steps) or random. Prints every critical point with |V + 35.5983| < 1e-3, saves each; target.npy = P355983403, accepted only for 35.5983403 <= -V < 35.5983404; susy.npy = P355983405.
- levels.py POINT NMAX,NLAN NAME KEY: program 1, all 70 masses at level 0 against the printed table (printed.json), then all physical scalar masses at levels 1..NMAX: the operator A compressed to the kernel of Pi; levels up to NLAN: lowest masses only, by Lanczos.
- levels2.py POINT NMAX NAME: program 2, the same masses from (4.40) of arXiv:2009.03347 term by term with its own construction of the 56; prints the largest difference to program 1.
Control: at the supersymmetric point no physical mass may lie below -9/4 at any level. All numbers here are floating point.
Needs numpy and scipy.
