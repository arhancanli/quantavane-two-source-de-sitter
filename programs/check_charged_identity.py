#!/usr/bin/env python3
"""Charged Lovelock holes, scalar modes: the identities behind the S-deformation, exact arithmetic modulo the prime 2^61-1 at random jets (a wrong identity passes with probability about 1e-17 each).
x=ln r, p=1/T, tau=rT'/T, rho=r(2T'^2-TT'')/(TT'), J=rho/tau, X=(n/2)[(n+1)mu-2nQ^2 r^(1-n)]/T, xi=n^2(n-1)Q^2 r^(1-n)/T, H=m+X, g=m+n (K=1), u=h Psi, y the electromagnetic variable (y^=sqrt(m) y), Z-u=H y^.
Background: f_x=2f+(2/n)(X-n), X_x=-tau X+xi, xi_x=-(n-1+tau)xi, tau_x=tau(1-rho+tau), p_x=-tau p, rho free.
1. The energy density of Takahashi's system (arXiv:1209.2867, (70)-(72), as in the public program charged_modes.c), written with u, y^, equals  D + (d/dx)[-(g/n)P u^2+(P f xi/H)(u^2+2H u y^)-(p f xi^2/(m H)) y^^2],
   D = P { f a^2+2(g/n)u a+(g/n)u^2 + (f xi/(m tau))Fz^2 + (g xi/(m tau))(1+2xi/(nH))W^2 - (2g xi/(nH))uW },  P=p tau/H^2, W=Z-u, a=u_x-xi Z/H, Fz=Z_x-((m tau+xi)/H)Z-a.
2. D + (P[(f th-g/n)u^2+(f xi ka/(m tau))W^2])_x = P { f(a+th u)^2 + (f xi/(m tau))(Fz+ka W)^2 + R0 u^2 + 2(xi/H)(f th+f ka-2g/n)uW + (xi/(m tau)) d W^2 },
   R0=(g/n-f th)(rho-2tau X/H)+(f th)_x+f th-f th^2, d=g(1+2xi/(nH))+(f ka)_x-(n-1)f ka-2f ka xi/H-f ka^2.
3. For 1/th=(n/g)(f+H Zs/(2tau X)), Zs=f_x+s:  R0 = (n th^2/g)(H/(2tau X)) B[s],  B[s]=J H Zs^2/(2X)-s^2-(f_x-2f)s-f(s_x+s tau X/H)+f xi(m Zs/(X H)-2/n).
4. Gauss-Bonnet, W=psi+a psi^2-la: with e=xi/X, t=n-1-tau: rho tau=n(n-1)-3nt+3t^2+e t, t_x=t(2t-n-1+e), e_x=-e(n-1+e).
5. n=4, s=-(1-o)f_x, ka=c Xi/(4f_x), Xi=xi/(1+be xi/g): R0 d-(m tau xi/H^2)(g/2-f th-f ka)^2 = (g^2 tau q/(2D^2)) { G(1+e q/2+E)-(e(1-q)/2)(o f_x+tau q f-2ph D)^2 }, q=X/H, D=o f_x+2tau q f (formulas of charged_d6.cpp).
Controls: each identity with one changed coefficient must fail."""
import random, sys
PR = (1 << 61) - 1; O = 5; rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); R = lambda: rng.randrange(1, PR)
class S:                                                 # truncated Taylor series in x
    __slots__ = ('c',)
    def __init__(s, c): s.c = c if isinstance(c, list) else [c % PR] + [0] * (O - 1)
    def __add__(s, o): o = o if isinstance(o, S) else S(o); return S([(a + b) % PR for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return S([-a % PR for a in s.c])
    def __sub__(s, o): return s + (-(o if isinstance(o, S) else S(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, S): return S([a * o % PR for a in s.c])
        return S([sum(s.c[i] * o.c[k - i] for i in range(k + 1)) % PR for k in range(O)])
    __rmul__ = __mul__
    def inv(s):
        i0 = pow(s.c[0], PR - 2, PR); r = [i0]
        for k in range(1, O): r.append(-i0 * sum(s.c[j] * r[k - j] for j in range(1, k + 1)) % PR)
        return S(r)
    def __truediv__(s, o): return s * o.inv() if isinstance(o, S) else s * pow(o, PR - 2, PR)
    def __rtruediv__(s, o): return s.inv() * o
    def d(s): return S([(i + 1) * s.c[i + 1] % PR for i in range(O - 1)] + [0])
fr = lambda a, b: a * pow(b, PR - 2, PR) % PR
def rnd(): return S([R() for _ in range(O)])
def flow(n, gb):
    f, X, xi, tau, p = [[R()] for _ in range(5)]; rh = [R() for _ in range(O)]
    for k in range(O - 1):
        c = lambda a, b: sum(a[i] * b[k - i] for i in range(k + 1)); K = pow(k + 1, PR - 2, PR); one = 1 if k == 0 else 0
        if gb: Tt, Xs, xs = S(tau + [0] * (O - k - 1)), S(X + [0] * (O - k - 1)), S(xi + [0] * (O - k - 1)); t = (n - 1) - Tt; rh = ((n * (n - 1) - 3 * n * t + 3 * t * t + xs / Xs * t) / Tt).c
        nf = (2 * f[k] + fr(2, n) * (X[k] - n * one)) * K % PR; nX = (-c(tau, X) + xi[k]) * K % PR; nx = (-(n - 1) * xi[k] - c(tau, xi)) * K % PR; nt = (tau[k] - c(tau, rh) + c(tau, tau)) * K % PR; np_ = -c(tau, p) * K % PR
        f.append(nf); X.append(nX); xi.append(nx); tau.append(nt); p.append(np_)
    if gb: Tt, Xs, xs = S(tau), S(X), S(xi); t = (n - 1) - Tt; rh = ((n * (n - 1) - 3 * n * t + 3 * t * t + xs / Xs * t) / Tt).c
    return [S(v) for v in (f, X, xi, tau, p, rh)]
zero = lambda s, k=2: all(v == 0 for v in s.c[:k])
def test(n, bad=0):
    m = R(); g = m + n; f, X, xi, tau, p, rho = flow(n, False); H = m + X; u, y = rnd(), rnd(); fx = f.d(); q = fr(1, n); P = p * tau / (H * H); W = H * y; Z = u + W; out = []
    # 1. charged_modes.c, multiplied by r dr=r^.. : rG=P, u_r=u_x/r, v=sqrt(n) e p y, n e^2 r^(1-n) p = xi
    Tpp = 2 * tau - rho                                  # r T''/T'
    L = 2 * (m * tau + xi) / H; fl = fx + f * (Tpp - (n - 2) - L); fk = -fx + f * ((2 * n - 2) + L)
    Ug = P * ((2 * m * tau / H - Tpp) * (g * q % PR) + xi / H * fl); Ue = p * xi * (g + 2 * g * q * xi / H + xi / H * fk); Uc = P * xi / H * (n * fl - 2 * g) * q * H
    yh = y; v2x = yh.d() - tau * yh; im = pow(m, PR - 2, PR)
    D0 = f * P * u.d() * u.d() + f * p * xi * v2x * v2x * im + Ug * u * u + Ue * yh * yh * im + 2 * Uc * u * yh
    a = u.d() - xi * Z / H; Fz = Z.d() - (m * tau + xi) / H * Z - a; k1 = g * q % PR
    Dn = P * (f * a * a + 2 * k1 * u * a + k1 * u * u + f * xi / (m * tau) * Fz * Fz + g * xi / (m * tau) * (1 + (2 + (bad == 1)) * q * xi / H) * W * W - 2 * k1 * xi / H * u * W)
    BT = -k1 * P * u * u + P * f * xi / H * (u * u + 2 * H * u * yh) - f * xi * xi * p / H * yh * yh * im; out.append(zero(D0 - Dn - BT.d()))
    # 2.
    th, ka = rnd(), rnd(); add = P * ((f * th - k1) * u * u + f * xi * ka / (m * tau) * W * W); R0 = (k1 - f * th) * (rho - 2 * tau * X / H) + (f * th).d() + f * th - f * th * th; fk2 = f * ka
    dd = g * (1 + 2 * q * xi / H) + fk2.d() - (n - 1 + (bad == 2)) * fk2 - 2 * fk2 * xi / H - fk2 * ka
    rhs = P * (f * (a + th * u) * (a + th * u) + f * xi / (m * tau) * (Fz + ka * W) * (Fz + ka * W) + R0 * u * u + 2 * xi / H * (f * th + fk2 - 2 * k1) * u * W + xi / (m * tau) * dd * W * W); out.append(zero(Dn + add.d() - rhs) if bad != 1 else True)
    # 3.
    s = rnd(); Zs = fx + s; t3 = k1 * (f + H * Zs / (2 * tau * X)).inv(); R3 = (k1 - f * t3) * (rho - 2 * tau * X / H) + (f * t3).d() + f * t3 - f * t3 * t3
    B = rho / tau * H * Zs * Zs / (2 * X) - s * s - (fx - 2 * f) * s - f * (s.d() + (1 + (bad == 3)) * s * tau * X / H) + f * xi * (m * Zs / (X * H) - 2 * q); out.append(zero(R3 - t3 * t3 * pow(k1, PR - 2, PR) * H / (2 * tau * X) * B))
    return out
def test_gb(n, bad=0):
    a, la, mu, Q2, x1 = R(), R(), R(), R(), R()          # x1 = r at the base point; r^k has series r0^k exp(k x)
    def rp(k):
        c = [pow(x1, k % (PR - 1), PR)]
        for j in range(1, O): c.append(c[-1] * k * pow(j, PR - 2, PR) % PR)
        return S(c)
    Y = 1 + 4 * a * la + 4 * a * (mu * rp(-n - 1) - Q2 * rp(-2 * n)); tau = (n - 1) + Y.d() / (2 * Y); t = (n - 1) - tau; e = fr(2 * n * (n - 1), 1) * Q2 * rp(1 - n) / ((n + 1) * mu - 2 * n * Q2 * rp(1 - n)); rho = 1 + tau - tau.d() / tau
    return [zero(rho * tau - (n * (n - 1) - 3 * n * t + 3 * t * t + (1 + (bad == 4)) * e * t)), zero(t.d() - t * (2 * t - (n + 1) + e)), zero(e.d() + e * (n - 1 + e))]
def test5(bad=0):
    n = 4; m = R(); g = m + 4; f, X, xi, tau, p, rho = flow(4, True); H = m + X; fx = f.d(); e = xi / X; q = X / H; t = 3 - tau; h4 = pow(4, PR - 2, PR); h2 = pow(2, PR - 2, PR)
    M1, A0, B0, c, be = [R() for _ in range(5)]; den = A0 * e + B0; o = (M1 + e * e / den).inv(); sx = -1 * (e * (2 * e * den - A0 * e * e) / (den * den) * o * o * (3 + e)); ig = pow(g, PR - 2, PR); Xi = xi / (1 + be * ig % PR * xi)
    ka = c * h4 % PR * Xi / fx; s = -((1 - o) * fx); Zs = o * fx; D = Zs + 2 * tau * q * f; th = g * h4 % PR * (f + H * Zs / (2 * tau * X)).inv(); R0 = (g * h4 % PR - f * th) * (rho - 2 * tau * X / H) + (f * th).d() + f * th - f * th * th
    dd = g * (1 + 2 * h4 * xi / H) + (f * ka).d() - 3 * f * ka - 2 * f * ka * xi / H - f * ka * ka; cc = g * h2 % PR - f * th - f * ka; lhs = R0 * dd - m * tau * xi / (H * H) * cc * cc
    J = (3 * (2 - t) * (2 - t) + e * t) / (tau * tau); sg = 1 - o; G = (J * o * o / (2 * q) + sg * o) * fx * fx - h2 * X * f * (sg * tau + o * e) + f * fx * (sg * tau * q + (1 - q) * o * e + sx)
    Fx = 2 * fx - h2 * X * (tau - e); wb = (1 + be * ig % PR * xi).inv(); E = c * h4 % PR * ig % PR * Xi * (1 - (6 + bad // 5 + tau + 2 * e * q) * f / fx - f * Fx / (fx * fx) + be * ig % PR * (3 + tau) * Xi * f / fx - c * h4 % PR * wb * xi * f / (fx * fx)); ph = c * h4 % PR * ig % PR * Xi * f / fx
    br = Zs + tau * q * f - 2 * ph * D; rhs = g * g % PR * h2 % PR * tau * q / (D * D) * (G * (1 + h2 * e * q + E) - h2 * e * (1 - q) * br * br); return [zero(lhs - rhs, 1), zero(Fx - fx.d())]
if __name__ == '__main__':
    good = True; N = 40
    for n in range(3, 10): good &= all(all(test(n)) for _ in range(N)) and all(all(test_gb(n)) for _ in range(N))
    good &= all(all(test5()) for _ in range(N)); print('identities 1-5, n=3..9, %d random jets each:' % N, good)
    ctl = [all(test(5, 1)), all(test(5, 2)), all(test(5, 3)), all(test_gb(5, 4)), all(test5(5))]; print('controls accepted:', sum(ctl), 'of 5')
    if not good or any(ctl): print('FAILED'); sys.exit(1)
    print('RESULT ALL CHECKS PASSED')
