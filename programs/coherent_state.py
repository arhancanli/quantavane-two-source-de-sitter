# Exact check of Lemma 2: the coherent state phi = M + (|x|^2 + 3 t^2)/6 of the free massless scalar field in four dimensions with the
# traceless energy-momentum tensor. Polynomials in (t, x, y, z, M) with rational coefficients; no floating point.
from fractions import Fraction as Q
N = 5                                                      # variables t, x, y, z, M
def P(d): return {k: Q(v) for k, v in d.items() if v}
def add(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + Q(c) * v
    return {k: v for k, v in r.items() if v}
def mul(a, b):
    r = {}
    for k, v in a.items():
        for l, w in b.items():
            m = tuple(i + j for i, j in zip(k, l)); r[m] = r.get(m, 0) + v * w
    return {k: v for k, v in r.items() if v}
def d(a, i): return P({k[:i] + (k[i] - 1,) + k[i + 1:]: v * k[i] for k, v in a.items() if k[i]})
def mon(i, n): return tuple(n if j == i else 0 for j in range(N))
ETA = (1, -1, -1, -1)
def box(a):
    r = {}
    for i in range(4): r = add(r, d(d(a, i), i), ETA[i])
    return r
def tensor(phi, xi):
    """T_mn = d_m phi d_n phi - eta_mn (d phi)^2 / 2 - xi (d_m d_n - eta_mn box) phi^2, lower indices"""
    grad = {}
    for i in range(4): grad = add(grad, mul(d(phi, i), d(phi, i)), ETA[i])
    sq = mul(phi, phi); bs = box(sq); T = {}
    for m in range(4):
        for n in range(4):
            t = add(mul(d(phi, m), d(phi, n)), d(d(sq, m), n), -xi)
            if m == n: t = add(add(t, grad, -Q(ETA[m], 2)), bs, xi * ETA[m])
            T[m, n] = t
    return T
def trace(T):
    r = {}
    for m in range(4): r = add(r, T[m, m], ETA[m])
    return r
def div(T, n):
    r = {}
    for m in range(4): r = add(r, d(T[m, n], m), ETA[m])
    return r
def field(ct): return P({mon(4, 1): 1, mon(0, 2): ct, mon(1, 2): Q(1, 6), mon(2, 2): Q(1, 6), mon(3, 2): Q(1, 6)})
def claimed(cx): return P({mon(4, 1): Q(-1, 3), mon(0, 2): Q(1, 3), mon(1, 2): cx, mon(2, 2): cx, mon(3, 2): cx})
ok = True
def test(name, value):
    global ok
    ok = ok and value; print(('passed  ' if value else 'FAILED  ') + name)
phi = field(Q(1, 2)); T = tensor(phi, Q(1, 6))
test('wave equation', box(phi) == {})
test('time derivative zero at t = 0', all(k[0] > 0 for k in d(phi, 0)))
test('symmetric', all(T[m, n] == T[n, m] for m in range(4) for n in range(4)))
test('trace zero', trace(T) == {})
test('conserved', all(div(T, n) == {} for n in range(4)))
test('T_00 = -M/3 + t^2/3 - |x|^2/27', T[0, 0] == claimed(Q(-1, 27)))
lap = {}
for i in (1, 2, 3): lap = add(lap, d(d(mul(phi, phi), i), i))
can = add(add({}, mul(d(phi, 0), d(phi, 0)), Q(1, 2)), {})
for i in (1, 2, 3): can = add(can, mul(d(phi, i), d(phi, i)), Q(1, 2))
test('T_00 = (positive density) - (1/6) Laplacian of phi^2', T[0, 0] == add(can, lap, Q(-1, 6)))
print('controls: these wrong statements must be rejected')
test('coefficient 1/8 instead of 1/6 does not give trace zero', trace(tensor(phi, Q(1, 8))) != {})
test('the field with t^2/3 instead of t^2/2 does not solve the wave equation', box(field(Q(1, 3))) != {})
test('T_00 with -|x|^2/18 is not the energy density', T[0, 0] != claimed(Q(-1, 18)))
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); raise SystemExit(0 if ok else 1)
