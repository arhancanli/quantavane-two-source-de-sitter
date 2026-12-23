# Steps 1 and 3 of the proof of Theorem 1. Parts A and B are exact, part C is floating point and an illustration for the free field.
from fractions import Fraction as Q
import numpy as np
ok = True
def test(name, value):
    global ok
    value = bool(value); ok = ok and value; print(('passed  ' if value else 'FAILED  ') + name)

# A. Symmetric A_mn with A(Nh) = 0 for all null rotations N_i that fix p = (1,1,0,...,0): N^T A + A N = 0, and eta^mn A_mn = 0.
def rank(rows):
    rows = [r[:] for r in rows if any(r)]; k = 0
    for c in range(len(rows[0]) if rows else 0):
        i = next((i for i in range(k, len(rows)) if rows[i][c]), None)
        if i is None: continue
        rows[k], rows[i] = rows[i], rows[k]; a = rows[k][c]; rows[k] = [x / a for x in rows[k]]
        for j in range(len(rows)):
            if j != k and rows[j][c]:
                b = rows[j][c]; rows[j] = [x - b * y for x, y in zip(rows[j], rows[k])]
        k += 1
    return k
def equations(d, traceless):
    eta = [1] + [-1] * (d - 1); p = [1, 1] + [0] * (d - 2); pl = [eta[i] * p[i] for i in range(d)]
    idx = {(m, n): i for i, (m, n) in enumerate((m, n) for m in range(d) for n in range(m, d))}
    var = lambda m, n: idx[min(m, n), max(m, n)]
    rows = []
    for e in range(2, d):                                  # N^m_n = p^m (e_e)_n - (e_e)^m p_n
        N = [[Q(p[m] * (eta[n] if n == e else 0) - (1 if m == e else 0) * pl[n]) for n in range(d)] for m in range(d)]
        assert all(sum(N[m][n] * p[n] for n in range(d)) == 0 for m in range(d))
        assert all(eta[m] * N[m][n] + eta[n] * N[n][m] == 0 for m in range(d) for n in range(d))
        for m in range(d):
            for n in range(m, d):
                r = [Q(0)] * len(idx)
                for k in range(d): r[var(k, n)] += N[k][m]; r[var(m, k)] += N[k][n]
                rows.append(r)
    if traceless:
        r = [Q(0)] * len(idx)
        for m in range(d): r[var(m, m)] += eta[m]
        rows.append(r)
    pp = [Q(0)] * len(idx)
    for (m, n), i in idx.items(): pp[i] = Q(pl[m] * pl[n])
    return rows, pp, len(idx)
for d in range(3, 9):
    rows, pp, n = equations(d, True)
    test(f'd = {d}: fixed functionals of a traceless h have dimension 1 and are spanned by p_m p_n',
         n - rank(rows) == 1 and all(sum(a * b for a, b in zip(r, pp)) == 0 for r in rows))
rows, pp, n = equations(4, False)
test('control: without the trace condition the dimension is 2, not 1', n - rank(rows) == 2)

# B. Free field phi0 + phi with the traceless tensor: f = 2 xi phi0 with xi = (d-2)/(4(d-1)); Ward identity: f = Delta phi0/(d-1), Delta = (d-2)/2.
test('d = 3..12: 2 xi = Delta/(d-1) = (d-2)/(2(d-1))',
     all(2 * Q(d - 2, 4 * (d - 1)) == Q(d - 2, 2) / (d - 1) == Q(d - 2, 2 * (d - 1)) for d in range(3, 13)))

# C. d = 4, t = (1,0,0,0), G(x) = exp(-(x_0^2+|x|^2)/2), psi(p) = const exp(-1/((|p|-a)(b-|p|))) on a < |p| < b.
# <0|T_00(0)|p> = f p^2, f = phi0/3; <p'|T_00(0)|p> = p p' + p.p' + |p-p'|^2/3; measure d^3p/((2 pi)^3 2|p|).
a, b = 0.1, 1.1
def matrix(phi0, R, n=80, nc=24):
    x = a + (b - a) * (np.arange(1, n)) / n; psi = np.exp(-1 / ((x - a) * (b - x))); h = (b - a) / n / R
    p = x / R; mu = p * h / (4 * np.pi**2); psi = R * psi / np.sqrt(np.sum((x / R) * h / (4 * np.pi**2) * (R * psi)**2))
    Ghat = lambda q2: R**4 * (2 * np.pi)**2 * np.exp(-R**2 * q2 / 2)        # q2 = q_0^2 + |q|^2
    off = phi0 / 3 * np.sum(mu * p**2 * Ghat(2 * p**2) * psi)
    c, w = np.polynomial.legendre.leggauss(nc)
    P, S, C = np.meshgrid(p, p, c, indexing='ij'); dist = P**2 + S**2 - 2 * P * S * C
    form = P * S * (1 + C) + dist / 3
    dia = np.einsum('i,j,k,ijk->', mu * psi, mu * psi, w / 2, form * Ghat((P - S)**2 + dist))
    return off, dia, np.linalg.eigvalsh(np.array([[0, off], [off, dia]]))[0]
print('   R        <0|A_R|Psi>    <Psi|A_R|Psi>   lowest value in the span, phi0 = 1')
res = {}
for R in (1, 10, 100, 1000):
    res[R] = matrix(1.0, R); print(f'{R:5d}  {res[R][0]:14.6f} {res[R][1]:14.6f} {res[R][2]:16.6f}')
test('the linear term grows like R', all(abs(res[R][0] / (R * res[1][0]) - 1) < 1e-10 for R in res))
test('the quadratic term does not grow', all(abs(res[R][1] / res[1][1] - 1) < 1e-10 for R in res))
test('the same values on a finer grid', all(abs(u / v - 1) < 1e-6 for u, v in zip(matrix(1.0, 10, 160, 40), res[10])))
test('lowest value: below -R |f Lambda|/2 for R = 100 and 1000', all(res[R][2] < -R * abs(res[1][0]) / 2 for R in (100, 1000)))
print('control: in the vacuum phi0 = 0 the values in the span must not go down')
test('phi0 = 0: the lowest value is 0 for all R', all(abs(matrix(0.0, R)[2]) < 1e-12 and matrix(0.0, R)[1] > 0 for R in (1, 10, 100, 1000)))
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); raise SystemExit(0 if ok else 1)
