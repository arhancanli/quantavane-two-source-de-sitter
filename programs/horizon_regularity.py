"""charged Lovelock, scalar mode e^{sigma(t+r*)} x smooth solution of (72) at a simple horizon: are h_vv, h_vr, h_rr, K and F_vr, F_vi, F_ri smooth?  exact mod p"""
import random, sys
from field_equations_charged import *
def go(n, seed, deg, ch=0):
    rg = random.Random(seed); rnd = lambda: rg.randrange(2, p - 2); i_ = inv0
    c = [rnd(), 1] + [rnd() for _ in range(deg - 1)]; r0, g, eps, sig = rnd(), rnd(), rnd(), rnd(); m = g - n; Q2 = eps * eps % p * i_(n * (n - 1)) % p
    psi0 = i_(r0 * r0); r = [r0, 1] + [0] * (N - 2); ri = inv(r)
    def W(psi, dv=0):
        o = con(0)
        for k in range(len(c) - 1, -1 + dv, -1): o = add(mul(o, psi), con(c[k] * (k if dv else 1)))
        return o
    psi = con(psi0); W1 = W(psi, 1)[0]; mu = (W(psi)[0] + Q2 * pow(i_(r0), 2 * n, p)) * pow(r0, n + 1, p) % p
    rhs = add(sc(mu, pw(ri, n + 1)), sc(-Q2, pw(ri, 2 * n)))
    for k in range(1, N): e = (W(psi)[k] - rhs[k]) % p; psi[k] = (psi[k] - e * i_(W1)) % p
    f = add(con(1), sc(-1, mul(mul(r, r), psi))); assert f[0] == 0
    T = mul(pw(r, n - 1), W(psi, 1)); T1 = d(T); f1 = d(f); A = add(con(2 * g), sc(n, mul(r, f1)), sc(-2 * n, f)); AT = mul(A, T); rn = pw(ri, n); hf = i_(2); ff = mul(f, f); fb = mul(f, f1)
    dd = lambda l: add(mul(ff, add(mul(l, l), d(l))), mul(fb, l)); lT1 = L(T1); lAT = L(AT)
    fbr = add(f1, mul(f, add(lT1, sc(-(n - 2), ri), sc(-2, lAT))))            # f * br
    lq = add(ri, sc(hf, lT1), sc(-1, lAT)); lb = sc(-(n - 2) * hf, ri); la = add(ri, sc(hf, lT1), sc(-1, L(A)))
    Vg = add(sc(g * i_(n), mul(mul(f, ri), add(sc(4 * m, mul(T1, inv(AT))), sc(-1, lT1)))), sc(2 * n * eps * eps, mul(mul(f, mul(rn, inv(AT))), fbr)), dd(lq))
    Vem = add(dd(lb), sc(g, mul(mul(f, mul(ri, ri)), add(con(1), sc(4 * eps * eps, mul(inv(AT), pw(ri, n - 1)))))), sc(2 * n * eps * eps, mul(mul(f, mul(rn, inv(AT))), add(mul(f, add(sc(2 * n - 2, ri), sc(2, lAT))), sc(-1, f1)))))
    X0 = add(sc(-4 * g * eps, mul(f, mul(ri, inv(T)))), sc(2 * n * eps, mul(mul(f, inv(T)), fbr)))
    if ch: Vg = add(Vg, f)
    cba = sc(i_(n), mul(rn, X0)); cab = sc(m, mul(mul(T1, inv(mul(A, A))), X0)); f0 = f[1]
    D1 = lambda a: add(sc(sig, a), mul(f, d(a)))
    def res(a, w):
        o1 = add(D1(D1(a)), sc(-sig * sig, a), sc(2, mul(mul(f, la), D1(a))), mul(add(dd(la), sc(-1, Vg)), a), sc(-1, mul(cba, w)))
        o2 = add(D1(D1(w)), sc(-sig * sig, w), sc(2, mul(mul(f, lb), D1(w))), mul(add(dd(lb), sc(-1, Vem)), w), sc(-1, mul(cab, a)))
        return o1, o2
    a, w = con(rnd()), con(rnd())
    for k in range(1, N):
        o1, o2 = res(a, w); v = i_(f0 * f0 * k * k + 2 * sig * f0 * k); a[k] = (a[k] - o1[k] * v) % p; w[k] = (w[k] - o2[k] * v) % p
    o = res(a, w); assert not any(o[0]) and not any(o[1])
    B = add(w, sc(n * eps, mul(inv(A), a)))
    K = add(sc(4 * n * eps, mul(mul(mul(r, f), rn), mul(inv(AT), B))), sc(-2, mul(inv(A), add(sc(n, mul(r, D1(a))), mul(add(con(g), sc(n, mul(mul(r, f), L(T)))), a)))))
    fH = add(sc(-g * i_(n), a), mul(r, D1(K)), sc(-i_(2 * n), mul(A, K))); fH0 = add(fH, mul(f, mul(mul(r, lT1), K))); fH1 = sc(sig, mul(r, add(a, K)))
    x = add(fH0, sc(-1, fH1)); y = add(fH0, fH, sc(-2, fH1)); return x[0] == 0, y[0] == 0 and y[1] == 0
if __name__ == '__main__':
    ok = True
    for n, deg in ((3, 2), (4, 2), (5, 3), (6, 3), (7, 3)):
        r = [go(n, s, deg) for s in (1, 2)]; k = go(n, 1, deg, 1); ok = ok and all(all(x) for x in r) and not all(k); print('D=%d degree of W %d: h_vr, h_rr smooth:' % (n + 2, deg), r, ' control:', k)
    assert ok; print('RESULT ALL CHECKS PASSED')
