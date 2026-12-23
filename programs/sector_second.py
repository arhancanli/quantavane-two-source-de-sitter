"""Second program for the SU(3,1) theory on the scalars fixed by Gamma: separate code and another basis of the 27 (three 3x3 matrices A, B, C with the cubic form
det A + det B + det C - tr ABC).  The potential is computed from its definition V = sum_M (5 tr X_M^2 + |X_M|^2).  Exact modulo a prime at random points for the closed form;
floating point for the mass matrix at the de Sitter vacuum."""
import itertools, random
import numpy as np
ok = []
def check(text, value): ok.append(bool(value)); print(('ok      ' if value else 'FAILED  ') + text, flush=True)
D = np.zeros((27, 27, 27)); I = np.eye(27); ix = lambda s, i, j: 9*s + 3*i + j
def put(a, b, c, v):
    for q in itertools.permutations((a, b, c)): D[q] = v
for s in range(3):
    for q in itertools.permutations(range(3)): put(*[ix(s, i, q[i]) for i in range(3)], round(np.linalg.det(np.eye(3)[list(q)])))
for i, j, k in itertools.product(range(3), repeat=3): put(ix(0, i, j), ix(1, j, k), ix(2, k, i), -1)
def in_e6(t): a = np.tensordot(t.T, D, ([1], [0])); return np.abs(a + a.transpose(1, 0, 2) + a.transpose(1, 2, 0)).max() == 0
def sl3(f, E):
    t = np.zeros((27, 27)); L = [np.zeros((3, 3))]*3; L[f] = E
    for s, (l, r) in enumerate(((L[0], L[1]), (L[1], L[2]), (L[2], L[0]))): t[9*s:9*s+9, 9*s:9*s+9] = np.kron(l, np.eye(3)) - np.kron(np.eye(3), r.T)
    return t
E01 = np.zeros((3, 3)); E01[0, 1] = 1; e3 = [sl3(f, E01) for f in range(3)]; H3 = [np.diag(a @ a.T - a.T @ a) for a in e3]
W = np.array([np.diag(sl3(f, np.diag(v))) for f in range(3) for v in ((1, -1, 0), (0, 1, -1))]).T; dif = {}
for m, n in itertools.permutations(range(27), 2): dif.setdefault(tuple(W[n] - W[m]), []).append((m, n))
def fourth():      # a root orthogonal to the three roots in sl(3)^3
    for prs in dif.values():
        if len(prs) != 6: continue
        h = np.zeros(27)
        for m, n in prs: h[m] -= 1; h[n] += 1
        if set(h) != {-1, 0, 1} or any(h @ q for q in H3): continue
        for sg in itertools.product((1, -1), repeat=5):
            t = np.zeros((27, 27))
            for (m, n), v in zip(prs, (1,) + sg): t[n, m] = v
            if in_e6(t): return t
es = [fourth()] + e3; ts = [a + a.T for a in es]; ks = [a - a.T for a in es]
check('four commuting root subalgebras', all(in_e6(t) and (t @ t @ t == t).all() and np.trace(t @ t) == 12 for t in ts) and all((a @ b == b @ a).all() for a, b in itertools.combinations(ts, 2)) and all((ts[r] @ ks[s] == ks[s] @ ts[r]).all() for r in range(4) for s in range(4) if r != s))
R = lambda r, s, g: (ks[r] + g*ks[s]) @ ts[r] @ ts[r] @ ts[s] @ ts[s]; DDt = np.tensordot(D, D, ([1], [2]))    # N T P Q
def X(Z, q=None):  # sqrt(10) X_MN^P
    red = (lambda a: a) if q is None else (lambda a: np.fmod(a, q)); return red(np.tensordot(D, Z, ([2], [1])) + np.tensordot(red(np.tensordot(D, Z, ([2], [0]))), DDt, ([1, 2], [3, 1])))
prs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
def family():      # signs of the planes for which the quadratic constraint holds for all z and the trace form has the signature of su(3,1)
    bas = [R(*q, g) for a in prs for q in a for g in (1, -1)]; xb = [X(b) for b in bas]; Q = np.array([[np.tensordot(a, x, ([1], [0])).ravel() for x in xb] for a in bas]).reshape(144, -1)
    Q = (Q.reshape(12, 12, -1) + Q.reshape(12, 12, -1).transpose(1, 0, 2)).reshape(144, -1); G = Q @ Q.T
    for e in itertools.product((0, 1), repeat=6):
        for o in itertools.product((1, -1), repeat=3):
            cs = []
            for z in ((1, 2, 3), (1, 2, -3), (5, -1, 2), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)):
                c = np.zeros(12)
                for i in range(3): c[4*i + e[2*i]] = z[i]; c[4*i + 2 + e[2*i + 1]] = o[i]*z[i]
                cs.append(c)
            if all(np.kron(c, c) @ G @ np.kron(c, c) < 1e-6 for c in cs):
                x = X(sum(a*b for a, b in zip(cs[-1], bas))); w = np.linalg.eigvalsh(np.tensordot(x, x, ([1, 2], [2, 1])))
                if ((w > 1e-6).sum(), (w < -1e-6).sum()) == (6, 9): return [bas[4*i + e[2*i]] + o[i]*bas[4*i + 2 + e[2*i + 1]] for i in range(3)]
Bz = family(); check('a tensor with six planes of rotation that satisfies the quadratic constraint, gauge algebra su(3,1)', Bz is not None)
q = 33554393; random.seed(7); inv2 = pow(2, -1, q); rat = {s: set() for s in itertools.product((1, -1), repeat=3)}; Zi = [b.astype(np.int64) for b in Bz]; ti = [t.astype(np.int64) for t in ts]; I2 = np.eye(27, dtype=np.int64); r2 = set()
def F(z, c, s):
    n = sum(a*a for a in z); v = n*sum(a*a - 1 for a in c)
    for i, (l, m) in enumerate(((1, 2), (0, 2), (0, 1))): v += 4*s[i]*z[l]*z[m]*(c[0]*c[i + 1] - c[l + 1]*c[m + 1])
    return 4*v % q
for _ in range(6):
    w = [random.randrange(2, q) for _ in range(4)]; z = [random.randrange(1, q) for _ in range(3)]; E = I2
    for a, t in zip(w, ti): b = pow(a, -1, q); E = E @ (I2 + (a - b)*inv2 % q*t + ((a + b)*inv2 - 1) % q*(t @ t)) % q
    Z = E @ (sum(a*b for a, b in zip(z, Zi)) % q @ E.T % q) % q; x = X(Z.astype(float), q).astype(np.int64) % q; v = int((5*(x*x.transpose(0, 2, 1) % q) + x*x % q).sum()) % q
    c = [(a*a + pow(a*a, -1, q))*inv2 % q for a in w]; u = np.fmod(np.tensordot(D, Z.astype(float), ([2], [0])), q).astype(np.int64); v2 = (int((Z*Z % q).sum()) + int((u*u.transpose(0, 2, 1) % q).sum())) % q; r2.add(v*pow(v2, -1, q) % q)
    for s in rat: rat[s].add(v*pow(F(z, c, s), -1, q) % q)
good = [s for s, r in rat.items() if len(r) == 1]
check('closed form of V at 6 random points modulo a prime (signs of z1, z2, z3 %s); sum(5 tr X^2 + |X|^2) = 12 V = 6 (|Z|^2 + sum tr (D_M Z)^2)' % good, len(good) == 1 and rat[good[0]] == {120} and r2 == {60})
# the vacuum: z = (1,1,1), cosh 2x = (1,2,2,2)
z = [1, 1, 1]
for e in itertools.product((1, -1), repeat=3):
    if (e[1]*e[2], e[0]*e[2], e[0]*e[1]) == good[0]: z = e
a = np.arccosh(2)/2; E = I
for t in ts[1:]: E = E @ (I + np.sinh(a)*t + (np.cosh(a) - 1)*t @ t)
Z = E @ sum(v*b for v, b in zip(z, Bz)) @ E.T; D2 = D.reshape(27, 729); rng = np.random.default_rng(3)
L = lambda Z: np.tensordot(D, Z, ([2], [0])).transpose(1, 0, 2).reshape(27, 729) @ D.reshape(729, 27); V = lambda Z: .5*((Z*Z).sum() + (L(Z)*Z.T).sum())
def gens(sg, n):   # orthonormal basis of the symmetric or antisymmetric part of e6
    r = rng.normal(size=(n + 3, 27, 27)); r = r + sg*r.transpose(0, 2, 1); u = np.array([m/6 + np.trace(m)*I/18 - (1/6)*(np.tensordot(D, m, ([1], [0])).transpose(0, 2, 1).reshape(27, 729) @ D.transpose(0, 2, 1).transpose(0, 2, 1).reshape(27, 729).T).T for m in r])
    s = np.linalg.svd(u.reshape(n + 3, 729), full_matrices=False); assert (s[1] > 1e-9*s[1][0]).sum() == n; return s[2][:n].reshape(n, 27, 27)
S, C = gens(1, 42), gens(-1, 36); ac = lambda p, Z: p @ Z + Z @ p.T; pz = np.array([ac(p, Z) for p in S]); lz = np.array([.5*(m + L(m).T) for m in pz]); g0 = .5*(Z + L(Z).T)
grad = 2*(pz*g0).sum((1, 2)); H = 2*np.tensordot(pz, lz, ([1, 2], [1, 2])); c = 2*np.tensordot(pz, np.array([p @ g0 + g0 @ p for p in S]), ([1, 2], [1, 2])); H += (c + c.T)/2
v = V(Z); w, U = np.linalg.eigh(H); m2 = 36*w/v; r = 433**.5; table = sorted([-24.] + [0.]*14 + [4*(29 - r)]*5 + [4*(29 + r)]*5 + [40.]*3 + [112.]*12 + [120.]*2)
h = 1e-3; p = np.tensordot(rng.normal(size=42), S, 1); ww, uu = np.linalg.eigh(p); fd = [V((uu*np.exp(k*h*ww)) @ uu.T @ Z @ (uu*np.exp(k*h*ww)) @ uu.T) for k in (1, 0, -1)]; cc = (S*p).sum((1, 2))
check('mass matrix against finite differences', abs((fd[0] + fd[2] - 2*fd[1])/h**2 - cc @ H @ cc) < 1e-3*abs(cc @ H @ cc))
check('at the vacuum: V = %.6f, |gradient| = %.0e, all 42 masses m^2 L^2 agree with table 14 of arXiv:2101.04149' % (v, abs(grad).max()), abs(v - 12) < 1e-9 and abs(grad).max() < 1e-9 and np.abs(m2 - table).max() < 1e-6)
al = np.concatenate([S, C]); B = np.array([ac(x, Z).ravel() for x in al]); ew, eu = np.linalg.eigh(B @ B.T); st = eu[:, ew < 1e-8]; mv = np.linalg.svd(st[:42]); rk = (mv[1] > 1e-6).sum(); zm = U[:, abs(m2) < 1e-5]
check('stabiliser of the tensor: dimension %d; it moves the vacuum in %d directions, and these are all %d massless directions' % (st.shape[1], rk, zm.shape[1]), st.shape[1] == 18 and rk == 14 == zm.shape[1] and abs(np.linalg.norm(zm.T @ mv[0][:, :rk])**2 - 14) < 1e-8)
cu = (S*sum(ts[1:])).sum((1, 2)); check('mass along the curve c(s) = 1 + s(c-1): m^2 L^2 = %.6f' % (36*(cu @ H @ cu)/(cu @ cu)/v), abs(36*(cu @ H @ cu)/(cu @ cu)/v + 24) < 1e-6)
print('RESULT ALL CHECKS PASSED' if all(ok) else 'RESULT NOT PASSED'); raise SystemExit(0 if all(ok) else 1)
