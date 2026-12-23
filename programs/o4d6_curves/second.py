"""SECOND PROGRAM for Theorem 37.  It shares no code with first.py, charts.py, table.py, exact.py, nor with the other programs of this repository.

Type IIA, dS4 x unimodular 6d group, one set of O4-planes along e4, one set of D6-branes along e1 e2 e3, constant fluxes, M_p=1, V=1, ad_{e4} of rank one: [e4,e5]=a e1.
For each of three families there is one curve of critical points of the four-dimensional potential V (33 left-invariant scalars), a graph over a^2 in (8,oo), and every point of it has a tachyon.

What is different from the first program
 * The equations are not a reduced list: they are dV/d(field)=0 for the 33 fields, V=1 and the Bianchi/Jacobi identities, expanded here as exact quadratic polynomials in 25 flux numbers.
   An independent subset of 22 is selected by exact elimination.  The second derivatives come from the same group action, polarised exactly.
 * The main range is done in the flux numbers themselves (only constant linear combinations), parameter a, no rescaled chart, no 1/a.
 * Test: radii polynomial (Newton-Kantorovich) around a path of degree K in the parameter; everything is expanded in the parameter first.  Ball arithmetic of Arb (python-flint).
 * End charts: parameter t itself with a^2=8+t^2 or a=1/t; the intervals contain t=0.

usage:  second.py exact      second.py 1|2|3      second.py controls
Controls: 'const' one constant changed in the lower half; 'family' lower half of the next family; 'random' random test directions.
"""
import sys, time
import numpy as np
from fractions import Fraction as Fr
from itertools import combinations
from flint import arb, arb_mat, arb_poly, fmpq, ctx
ctx.prec = 212
K = 12                                        # degree of the path
TI = 1e-300
E4 = 3                                        # e4 (O-plane direction) has index 3; D6 along indices 0,1,2

# ------------------------------------------------------------------ 1. forms, group action, potential
def srt(I):
    I = list(I); s = 1
    for i in range(len(I)):
        for j in range(len(I)-1-i):
            if I[j] > I[j+1]: I[j], I[j+1] = I[j+1], I[j]; s = -s
    return s, tuple(I)
def put(o, I, v):
    if len(set(I)) == len(I):
        s, J = srt(I); o[J] = o.get(J, 0) + s*v
def wedge(x, y):
    o = {}
    for I, v in x.items():
        for J, w in y.items(): put(o, I+J, v*w)
    return o
def dee(w, f):                                # de^a = - sum_{b<c} f^a_bc e^bc
    o = {}
    for I, v in w.items():
        for i, a in enumerate(I):
            for (x, b, c), fv in f.items():
                if x == a: put(o, I[:i]+(b, c)+I[i+1:], v*fv*(-1)**(i+1))
    return o
C2, C3, C4 = (list(combinations(range(6), k)) for k in (2, 3, 4))
SLOT = [('f', (a,)+p) for a in range(6) for p in C2] + [('H', p) for p in C3] + [('F2', p) for p in C2] + [('F4', p) for p in C4]
POS = {s: i for i, s in enumerate(SLOT)}; ND = len(SLOT)
def operator(X):
    """generator of (dilaton d, metric h, B, C1, C3) acting on the vector (f,H,F2,F4)"""
    d, h, B, c1, c3 = X; tr = np.trace(h); G = np.zeros((ND, ND)); nz = [[b for b in range(6) if h[a, b]] for a in range(6)]
    def out(col, kind, form):
        for I, v in form.items(): G[POS[kind, I], col] += v
    for col, (kind, I) in enumerate(SLOT):
        G[col, col] += d if kind in ('f', 'H') else 2*d+tr/2
        if kind == 'f':
            a, b, c = I; f = {I: 1}
            for x in nz[a]: G[POS['f', (x, b, c)], col] += h[x, a]
            for lo, keep, first in ((b, c, True), (c, b, False)):
                for x in nz[lo]:
                    if x != keep: s, J = srt((x, keep) if first else (keep, x)); G[POS['f', (a,)+J], col] -= s*h[lo, x]
            out(col, 'H', dee(B, f)); out(col, 'F2', dee(c1, f)); out(col, 'F4', dee(c3, f))
        else:
            o = {}
            for i, a in enumerate(I):
                for x in nz[a]: put(o, I[:i]+(x,)+I[i+1:], -h[a, x])
            out(col, kind, o)
            if kind == 'H': out(col, 'F4', {J: -v for J, v in wedge({I: 1}, c1).items()})
            if kind == 'F2': out(col, 'F4', wedge(B, {I: 1}))
    return G
def fields():
    Z = np.zeros((6, 6)); T = [i for i in range(6) if i != E4]; L = [('d', (1, Z, {}, {}, {}), 2.)]
    def e(i, j): m = np.zeros((6, 6)); m[i, j] = m[j, i] = 1; return m
    L += [('h', (0, e(i, i), {}, {}, {}), 1.) for i in range(6)] + [('h', (0, e(i, j), {}, {}, {}), 2.) for i, j in combinations(T, 2)]
    L += [('B', (0, Z, {srt((E4, i))[1]: srt((E4, i))[0]}, {}, {}), .5) for i in T] + [('C1', (0, Z, {}, {(E4,): 1}, {}), .5)] + [('C3', (0, Z, {}, {}, {p: 1}), .5) for p in combinations(T, 3)]
    return L                                  # last entry: kinetic form 2 d'^2 + tr h'^2 + B'^2/2 + C'^2/2 (sum over independent components)
RAW = 'a al f425 f435 f465 H125 H135 H156 H356 H256 H235 H236 F36 F26 F23 F25 F35 F15 F16 F1346 F1246 F1234 F1245 F1345 F2346'.split(); NR = len(RAW); IA, IT, IH = RAW.index('a'), RAW.index('F16'), RAW.index('H236')
RR = [i for i, n in enumerate(RAW) if n[0] == 'F']
def embedding():
    M = np.zeros((ND, NR)); f = {'a': (0, 3, 4), 'al': (3, 0, 4), 'f425': (3, 1, 4), 'f435': (3, 2, 4), 'f465': (3, 5, 4)}
    for k, n in enumerate(RAW):
        if n in f: a, b, c = f[n]; s, J = srt((b, c)); M[POS['f', (a,)+J], k] = s
        else: I = tuple(int(c)-1 for c in n[1:]); M[POS[('H' if n[0] == 'H' else 'F%d' % len(I)), I], k] = 1
    return M
class Q(dict):                                # polynomial {sorted tuple of variables: Fraction}
    def __add__(s, o):
        r = Q(s)
        for k, v in (o if isinstance(o, Q) else Q({(): Fr(o)})).items():
            r[k] = r.get(k, 0)+v
            if not r[k]: del r[k]
        return r
    __radd__ = __add__
    def __mul__(s, o):
        if not isinstance(o, Q): return Q({k: v*o for k, v in s.items() if o})
        r = Q()
        for k, v in s.items():
            for l, w in o.items(): r = r+Q({tuple(sorted(k+l)): v*w})
        return r
    __rmul__ = __mul__
    def __neg__(s): return s*Fr(-1)
    def __sub__(s, o): return s+(-o)
var = lambda n: Q({(RAW.index(n),): Fr(1)})
def quad(A):                                  # x^T A x, dyadic matrix
    A = (A+A.T)/2; return Q({(i, j): Fr(float(A[i, j]))*(1 if i == j else 2) for i in range(NR) for j in range(i, NR) if A[i, j]})
def potential(sign4=1):
    """V, V' (33), exact table of V'' (33x33xNRxNR, T and t4 kept apart), Bianchi and Jacobi polynomials"""
    L = fields(); N = len(L); G = np.array([operator(X) for _, X, _ in L]); Em = embedding(); M = np.eye(ND)/4
    for a in range(6):                        # -R/2 = (1/4) sum_{b<c} (f^a_bc)^2 + (1/4) f^a_bc f^b_ac
        for b in range(6):
            for c in range(6):
                if b != c and a != c: s, J = srt((b, c)); t, I = srt((a, c)); M[POS['f', (a,)+J], POS['f', (b,)+I]] += s*t/4
    M = (M+M.T)/2; ME = M@Em; GE = G@Em; W = np.zeros((N, N, NR, NR)); MGE = M@GE
    GG = (G.reshape(N*ND, ND)@GE.transpose(1, 0, 2).reshape(ND, N*NR)).reshape(N, ND, N, NR)
    W = 2*np.einsum('iak,jal->ijkl', GE, MGE, optimize=True)+(lambda S: S+S.transpose(1, 0, 2, 3))(np.einsum('iajk,al->ijkl', GG, ME, optimize=True)); W = (W+W.transpose(0, 1, 3, 2))/2; W = (W+W.transpose(1, 0, 2, 3))/2
    h = np.array([X[1] for _, X, _ in L]); d = np.array([X[0] for _, X, _ in L]); tr = np.trace(h, axis1=1, axis2=2); e4 = 3*d-tr/2+h[:, E4, E4]; e6 = 3*d-tr/2+h[:, 0, 0]+h[:, 1, 1]+h[:, 2, 2]
    W4 = -np.outer(e4, e4)/2; W6 = (np.outer(e6, e6)+2*np.einsum('iab,jab->ij', h[:, :3, 3:], h[:, :3, 3:]))/2
    x = [var(n) for n in RAW]; form = {'f': {}, 'H': {}, 'F2': {}, 'F4': {}}
    for r in range(ND):
        for k in range(NR):
            if Em[r, k]: form[SLOT[r][0]][SLOT[r][1]] = x[k]*Fr(int(Em[r, k]))
    f, H, F2, F4 = form['f'], form['H'], form['F2'], form['F4']; b2 = dee(F2, f); b4 = dee(F4, f)
    for I, v in wedge(H, F2).items(): b4[I] = b4.get(I, Q())-v
    T = -b2.pop((3, 4, 5)); t4 = b4.pop((0, 1, 2, 4, 5))*Fr(sign4); extra = list(b2.values())+list(b4.values())+list(dee(H, f).values())+list(wedge(H, F4).values())
    fa = {}
    for (a, b, c), v in f.items(): fa[a, b, c] = v; fa[a, c, b] = -v
    for a in range(6):
        for p in C3: extra.append(sum((fa[g, p[i], p[(i+1) % 3]]*fa[a, g, p[(i+2) % 3]] for g in range(6) for i in range(3) if (g, p[i], p[(i+1) % 3]) in fa and (a, g, p[(i+2) % 3]) in fa), Q()))
    V = quad(Em.T@M@Em)+t4*Fr(-1, 2)+T*Fr(1, 2); V1 = [quad(2*GE[i].T@ME)+t4*Fr(float(-e4[i]))*Fr(1, 2)+T*Fr(float(e6[i]))*Fr(1, 2) for i in range(N)]
    return dict(V=V, V1=V1, W=W, W4=W4, W6=W6, T=T, t4=t4, extra=[e for e in extra if e], kin=np.array([k for _, _, k in L]), h=h, N=N)
def reduce_(p, basis):
    p = dict(p)
    for lead, q in basis:
        c = p.get(lead)
        if c:
            for k, v in q.items():
                p[k] = p.get(k, 0)-c*v
                if not p[k]: del p[k]
    return p
def independent(L):
    B, keep = [], []
    for p in L:
        r = reduce_(p, B)
        if r: l = min(r); c = r[l]; B.append((l, {k: v/c for k, v in r.items()})); keep.append(p)
    return B, keep

# ------------------------------------------------------------------ 2. charts: every flux number as {(power of s, variables): Fraction}
class P(dict):
    def __add__(s, o):
        r = P(s)
        for k, v in o.items():
            r[k] = r.get(k, 0)+v
            if not r[k]: del r[k]
        return r
    def __mul__(s, o):
        if not isinstance(o, P): return P({k: v*o for k, v in s.items() if o})
        r = P()
        for (p, k), v in s.items():
            for (q, l), w in o.items(): r = r+P({(p+q, tuple(sorted(k+l))): v*w})
        return r
    __rmul__ = __mul__
    def __neg__(s): return s*Fr(-1)
    def __sub__(s, o): return s+(-o)
S_ = lambda p, c=1: P({(p, ()): Fr(c)})
CX = 'A1 A2 B1 B2 p1 p2 q1 q2 k1 k2 m1 m2'.split(); h2 = Fr(1, 2)
def raw_of(c):
    """flux numbers from the combinations  beta_+-, pi_+-, kappa_+- (charge basis), C, P, beta_n=r+is, ze=al+tau"""
    z = P(); g = lambda n: c.get(n, z)
    return dict(a=g('a'), al=g('ze')-g('tau'), f425=(g('A1')+g('B1'))*h2, f435=(g('A2')+g('B2'))*h2, f465=g('r'), H125=(g('A2')-g('B2'))*h2, H135=(g('B1')-g('A1'))*h2, H156=-g('s'), H356=-g('C1'), H256=g('C2'), H235=g('cn'), H236=g('h'),
        F36=(g('q2')-g('p2'))*h2, F26=(g('q1')-g('p1'))*h2, F23=-g('P2'), F25=-(g('k1')+g('m1'))*h2, F35=-(g('k2')+g('m2'))*h2, F15=g('w'), F16=g('tau'), F1346=-(g('p1')+g('q1'))*h2, F1246=(g('p2')+g('q2'))*h2, F1234=g('P1'), F1245=(g('k2')-g('m2'))*h2, F1345=(g('m1')-g('k1'))*h2, F2346=g('g'))
def comb_of(x):
    """inverse of raw_of, for numbers (balls)"""
    return dict(a=x['a'], ze=x['al']+x['F16'], tau=x['F16'], cn=x['H235'], g=x['F2346'], w=x['F15'], h=x['H236'], A1=x['f425']-x['H135'], A2=x['f435']+x['H125'], B1=x['f425']+x['H135'], B2=x['f435']-x['H125'], r=x['f465'], s=-x['H156'], C1=-x['H356'], C2=x['H256'], P1=x['F1234'], P2=-x['F23'],
        p1=-x['F1346']-x['F26'], q1=-x['F1346']+x['F26'], p2=x['F1246']-x['F36'], q2=x['F1246']+x['F36'], k1=-x['F25']-x['F1345'], m1=-x['F25']+x['F1345'], k2=x['F1245']-x['F35'], m2=-x['F1245']-x['F35'])
# exponents of t at the two ends (data: they only choose the chart)
XL = {1: 'Dh 2 Sh -2 Dc 2 Sc -2 Dg 2 DA1 1 DA2 2 SA1 -3 SA2 -2 DB1 3 DB2 2 SB1 -1 SB2 -2 Dr 2 Sr -2 C1 3 s 3 k1 3 k2 2 m1 3 m2 2', 2: 'Dh 3 Sh -3 Dc 2 Sc -2 Dg 2 DA1 3 DA2 2 SA1 -1 SA2 -2 DB1 1 DB2 2 SB1 -3 SB2 -2 Dr 2 Sr -2 C1 3 s 3 k1 2 k2 3 m1 2 m2 3',
      3: 'Dh 3 Sh -3 Dc 2 Sc -2 Dg 2 DA1 1 SA1 -3 DB1 1 SB1 -3 p2 3 q2 3 Dr 2 Sr -2 Ds 2 Ss -2 C1 3 C2 3 k1 2 k2 4 m1 2 m2 4'}
XI = {1: 'T0 0 tau_ 1 cn_ 1 g_ 1 A_ 1 p1 -1 k1 0 h_ 2 U 0 w 2 s 2 m1 2 A2 1 B1 1 B2 1 p2 1 q1 1 q2 1 k2 0 m2 0 C1 0 P1 0 r 0', 2: 'tau -1 cn -1 g -1 w -1 h -1 B1 -1 q1 -1 m1 -1 s 1 A1 1 p1 1 k1 1 C1 0 P1 0 r 0 A2 0 B2 0 p2 0 q2 0 k2 0 m2 0',
      3: 'tau -1 cn -1 g -1 w -1 h -1 A1 -1 B1 -1 p1 -1 q1 -1 k1 -1 m1 -1 p2 1 q2 1 k2 1 m2 1 C1 0 C2 0 P1 0 P2 0 r 0 s 0'}
MI = {1: 'tau cn g w h Ap p1 k1 s m1 A2 B1 B2 p2 q1 q2 k2 m2 C1 P1 r'.split()}
def expo(s): s = s.split(); return dict(zip(s[::2], map(int, s[1::2])))
def chart(fam, kind):
    """kind: midL, midI (parameter a), low (a^2=8+t^2), inf (a=1/t).  returns names, substitution, extra rows, function numbers->coordinates, scale power"""
    L = kind in ('midL', 'low'); end = kind in ('low', 'inf'); ex = expo((XL if L else XI)[fam]); names = list(ex); extra = []
    if kind == 'midI' and fam == 1: names = MI[1]; ex = dict.fromkeys(names, 0)
    if not end: ex = dict.fromkeys(names, 0)
    v = lambda n, p=None: P({(ex[n] if p is None else p, (n,)): Fr(1)}) if n in ex else P(); c = {}
    if L:
        for D, S, x, y in (('Dh', 'Sh', 'h', 'w'), ('Dc', 'Sc', 'cn', 'tau')): c[x] = (v(D)+v(S))*h2; c[y] = (v(S)-v(D))*h2 if x == 'cn' else (v(D)-v(S))*h2
        for A, p in ('Ap', 'Bq'):
            for i in '12': c[A+i] = (v('D'+A+i)+v('S'+A+i))*h2; c[p+i] = (v('D'+A+i)-v('S'+A+i))*h2+v(p+i)
        c['r'] = (v('Dr')+v('Sr'))*h2; c['P1'] = (v('Dr')-v('Sr'))*h2; c['s'] = v('s')+(v('Ds')+v('Ss'))*h2; c['P2'] = (v('Ds')-v('Ss'))*h2
        for n in 'C1 C2 k1 k2 m1 m2'.split(): c[n] = v(n)
        names = names+['ze']; ex['ze'] = 0; c['ze'] = v('ze'); c['g'] = v('Dg')-c['ze']+c['tau']
        if kind == 'low': names = names+['aa']; ex['aa'] = 0; c['a'] = v('aa'); extra = [c['a']*c['a']-S_(0, 8)-S_(2)]
        else: c['a'] = S_(1)
    else:
        for n in names: c[n] = v(n)
        if kind == 'midI': c['a'] = S_(1); names = names+['ze']; ex['ze'] = 0; c['ze'] = v('ze')
        else: c['a'] = S_(-1); c['ze'] = S_(1, 6)-S_(-1)
        if kind == 'midI' and fam == 1: c['A1'] = v('Ap')-v('p1')
        if kind == 'inf' and fam == 1: c['tau'] = v('T0', -1)+v('tau_'); c['cn'] = S_(-1, Fr(-1, 2))+v('cn_'); c['g'] = S_(-1, h2)+v('g_'); c['A1'] = v('A_')-c['p1']; c['h'] = v('U')+v('h_'); extra = [v('T0')*v('T0')+v('T0')-S_(0, Fr(1, 4)), v('U')-P({(0, ('k1', 'p1')): Fr(1)})]
    raw = raw_of(c)
    def coords(x, s):
        q = comb_of(x); o = {}
        for D, S, n, m in (('Dh', 'Sh', 'h', 'w'), ('DA1', 'SA1', 'A1', 'p1'), ('DA2', 'SA2', 'A2', 'p2'), ('DB1', 'SB1', 'B1', 'q1'), ('DB2', 'SB2', 'B2', 'q2'), ('Dr', 'Sr', 'r', 'P1'), ('Ds', 'Ss', 's', 'P2')): o[D] = q[n]+q[m]; o[S] = q[n]-q[m]
        o.update(Dc=q['cn']-q['tau'], Sc=q['cn']+q['tau'], Dg=q['g']+x['al'], aa=q['a'], Ap=q['A1']+q['p1'], A_=q['A1']+q['p1'], T0=(arb(2).sqrt()-1)/2, U=q['p1']*q['k1'], **{k: w for k, w in q.items() if k != 'a'})
        if kind == 'inf' and fam == 1: o['U'] = o['U']*s; o.update(tau_=q['tau']-o['T0']/s, cn_=q['cn']+1/(2*s), g_=q['g']-1/(2*s), h_=q['h']-o['U'])
        return [o[n]*s**(-ex[n]) if ex[n] else o[n] for n in names]
    return names, raw, extra, coords, {'low': 3, 'inf': 1}.get(kind, 0), ex
def substitute(eq, raw):
    r = P()
    for k, c in eq.items():
        t = S_(0, c)
        for i in k: t = t*raw[RAW[i]]
        r = r+t
    return r
def shift(p): m = min(k[0] for k in p); return P({(k[0]-m, k[1]): v for k, v in p.items()})
def regularise(rows):
    """row operations over Q[t,1/t] until the parts at t=0 are linearly independent (exact)"""
    rows = [shift(r) for r in rows]; n = 0
    while True:
        done = True; piv = []                 # piv: (leading monomial, reduced leading part, combination of rows)
        for i, r in enumerate(rows):
            L = {k[1]: v for k, v in r.items() if k[0] == 0}; comb = {i: Fr(1)}
            for m, q, cq in piv:
                c = L.get(m)
                if c:
                    f = c/q[m]
                    for k, v in q.items():
                        L[k] = L.get(k, 0)-f*v
                        if not L[k]: del L[k]
                    for k, v in cq.items(): comb[k] = comb.get(k, 0)-f*v
            if not L:
                new = P()
                for k, v in comb.items(): new = new+rows[k]*v
                assert comb[i] == 1
                if new: rows[i] = shift(new); n += 1
                else: del rows[i]              # this row is an exact rational combination of the others
                done = False; break
            piv.append((min(L), L, comb))
        if done: return rows, n

# ------------------------------------------------------------------ 3. radii polynomial test
Aq = lambda c: arb(fmpq(c.numerator, c.denominator))
def up(x): return float(abs(x).upper())*(1+1e-15)+TI
mid = lambda x: x.mid()
def ipow(b, n):                                # integer power by multiplication (balls may contain 0)
    r = arb(1)
    for _ in range(n): r = r*b
    return r
class System:
    def __init__(s, rows, names):
        s.names = names; s.n = n = len(names); assert len(rows) == n, (len(rows), n); ix = {v: i for i, v in enumerate(names)}; mons = {}
        for r, e in enumerate(rows):
            for (p, vs), c in e.items(): assert p >= 0 and len(vs) <= 2; mons.setdefault((p, tuple(sorted(ix[v] for v in vs))), []).append((r, Aq(c)))
        s.m = sorted(mons.items()); s.pm = max(k[0] for k, _ in s.m); s.qm = [(k, t) for k, t in s.m if len(k[1]) == 2]
        C = [[arb(0)]*len(s.qm) for _ in range(n)]
        for j, (k, t) in enumerate(s.qm):
            for r, c in t: C[r][j] = c
        s.Cq = arb_mat(C); s.qi = np.array([k[1] for k, _ in s.qm]); s.qp = np.array([k[0] for k, _ in s.qm])
    def value(s, Y, sp):
        G = [arb_poly([0])]*s.n
        for (p, vs), t in s.m:
            q = sp[p]
            for i in vs: q = q*Y[i]
            for r, c in t: G[r] = G[r]+q*c
        return G
    def jac(s, Y, sp):
        J = {}; mem = {}
        for (p, vs), t in s.m:
            for k, j in enumerate(vs):
                o = vs[:k]+vs[k+1:]
                if (p, o) not in mem: mem[p, o] = sp[p]*Y[o[0]] if o else sp[p]
                q = mem[p, o]
                for r, c in t: J[r, j] = J[r, j]+q*c if (r, j) in J else q*c
        return J
def coeffmat(L, n, m=1, deg=None):
    """list of arb_mat, one per power of theta; L: dict (r,c)->arb_poly"""
    co = {k: v.coeffs() for k, v in L.items()}; D = max(len(v) for v in co.values()); out = []
    for d in range(D):
        A = [[arb(0)]*m for _ in range(n)]
        for (r, c), v in co.items():
            if d < len(v): A[r][c] = v[d]
        out.append(arb_mat(A))
    return out
def tube(S, Y, sc, r):
    """Y: start (list of arb_poly in theta).  Returns None or the certified tube: for every theta in [-1,1], s=sc+r theta, exactly one zero in |y-Y(theta)|<=rho1 w, and it satisfies |y-Y(theta)|<=rho0 w"""
    n = S.n; sg = arb_poly([arb(sc), arb(r)]); sp = [arb_poly([1])]
    for _ in range(S.pm): sp.append(sp[-1]*sg)
    s0 = [arb_poly([q.coeffs()[0]]) for q in sp]; y = [arb_poly([mid(q(arb(0)))]) for q in Y]
    try:
        for _ in range(4):
            J0 = coeffmat(S.jac(y, s0), n, n)[0]; B = J0.inv(); G = arb_mat([[(g.coeffs() or [arb(0)])[0]] for g in S.value(y, s0)]); d = B*G; y = [arb_poly([mid(y[i].coeffs()[0]-d[i, 0]) if y[i].coeffs() else mid(-d[i, 0])]) for i in range(n)]
            if max(float(abs(d[i, 0]).mid())/(1e-30+float(abs(y[i](arb(0))).mid())) for i in range(n)) < 1e-25: break
        J0 = coeffmat(S.jac(y, s0), n, n)[0]; B = J0.inv()
    except ZeroDivisionError: return None
    B = arb_mat([[mid(B[i, j]) for j in range(n)] for i in range(n)]); Y = [arb_poly([(y[i].coeffs() or [arb(0)])[0]]+[mid(c) for c in Y[i].coeffs()[1:K+1]]) for i in range(n)]
    for it in range(K+2):                     # path coefficients (approximate; no rigour needed)
        R = S.value(Y, sp); Rm = arb_mat([(lambda c: (c+[arb(0)]*(K+1))[:K+1])(g.coeffs()) for g in R]); D = B*Rm
        ch = max(abs(float(D[i, k].mid()))/(1e-30+abs(float(y[i](arb(0)).mid()))) for i in range(n) for k in range(K+1)); Y = [arb_poly([mid(c) for c in ((Y[i].coeffs()+[arb(0)]*(K+1))[k]-D[i, k] for k in range(K+1))]) for i in range(n)]
        if ch < 1e-22: break
    # rigorous part: Y has exact coefficients
    R = S.value(Y, sp); dg = max(len(g.coeffs()) for g in R); D = B*arb_mat([(g.coeffs()+[arb(0)]*dg)[:dg] for g in R]); eta = np.array([sum(up(D[i, k]) for k in range(dg)) for i in range(n)])*(1+1e-12)
    Z = np.zeros((n, n))
    for k, A in enumerate(coeffmat(S.jac(Y, sp), n, n)): A = B*A; Z += np.array([[up(A[i, j]-(1 if k == 0 and i == j else 0)) for j in range(n)] for i in range(n)])
    Z *= 1+1e-12; smax = up(arb(sc))+up(arb(r)); CB = B*S.Cq; Cu = np.array([[up(CB[i, j]) for j in range(CB.ncols())] for i in range(n)])*(np.maximum(smax, TI)**S.qp*(1+1e-12))
    yc = np.array([abs(float(q(arb(0)).mid())) for q in Y]); w = np.maximum(yc, 1e-6*yc.max()); w0 = 1e-9*w
    for _ in range(60): v = Z@w; w = np.maximum(v/max((v/w).max(), 1e-300)+.02*w, w0); w /= w.max()
    z1 = ((Z@w)/w).max()*(1+1e-12); Y0 = (eta/w).max()*(1+1e-12); z2 = ((Cu@(w[S.qi[:, 0]]*w[S.qi[:, 1]]))/w).max()*(1+1e-12)
    if not z1 < .8: return dict(ok=False, z1=z1)
    rho0 = 1.1*Y0/(1-z1)+TI; rho1 = .9*(1-z1)/(2*z2); ok = (Y0+z1*rho0+z2*rho0**2)*(1+1e-12) <= rho0 and (z1+2*z2*rho1)*(1+1e-12) < 1 and rho0 < rho1
    return dict(ok=bool(ok), z1=z1, Y=Y, w=w, rho0=rho0, rho1=rho1, sc=sc, r=r, Bn=0)
def at(tb, s):
    """enclosure of the solution at the parameter s (ball inside the tube)"""
    th = (s-arb(tb['sc']))/arb(tb['r']); assert up(th) <= 1, 'outside the tube'; return [q(th) for q in tb['Y']], tb['rho0']*tb['w']*(1+1e-14)
def inside(y, e, tb, s):
    """is the solution y+-e the zero of tb at s: it must lie in the uniqueness box (then it is the same), and the two enclosures must meet"""
    z, ez = at(tb, s); d = np.array([up(p-q) for p, q in zip(y, z)])+e; u = d/tb['w']; return bool(u.max()*(1+1e-12) <= tb['rho1']) and all((p+arb(0, float(b))).overlaps(q+arb(0, float(c))) for p, b, q, c in zip(y, e, z, ez)), u.max(), tb['rho1']
def march(S, Y, s0, s1, r, hook, budget):
    t0 = time.process_time(); D = 1 if s1 > s0 else -1; tubes = []; c = s0; rej = 0
    while True:
        tb = tube(S, Y, c, r); ok = bool(tb and tb['ok'])
        if ok and tubes:
            p = tubes[-1]; link = p['sc']+D*.975*p['r']; ok = abs(link-c) < r and inside(*at(p, arb(link)), tb, arb(link))[0]
        if ok: tb['info'] = hook(tb); ok = tb['info'] is not None
        if not ok:
            rej += 1; r *= .6
            if rej > 5000 or r < 1e-14*max(abs(c), 1e-3) or time.process_time()-t0 > budget: return tubes, False, rej
        else:
            tubes.append(tb)
            if (tb['sc']+D*tb['r']-s1)*D > 0: return tubes, True, rej
            if time.process_time()-t0 > budget: return tubes, False, rej
            r *= 1.3 if tb['z1'] < .06 else (1.05 if tb['z1'] < .1 else .85)
        p = tubes[-1] if tubes else None
        if p: c = p['sc']+D*(.95*p['r']+r); q = arb_poly([(arb(c)-arb(p['sc']))/arb(p['r']), arb(r)/arb(p['r'])]); Y = [f(q) for f in p['Y']]

# ------------------------------------------------------------------ 4. what is certified on each tube
def make_hook(pot, names, raw, m, need_mass, rng=None):
    """scaled fluxes xi = s^m x are polynomials in s and y; T>0, t4>0, h^2/t4, and a negative direction of V''"""
    ix = {n: i for i, n in enumerate(names)}; X = [[(p+m, [ix[v] for v in k], Aq(c), float(c)) for (p, k), c in raw[n].items()] for n in RAW]; assert all(t[0] >= 0 for x in X for t in x)
    pt = min([k[0] for k in raw['F16']]); XT = [(p-pt, ix[k[0]], Aq(c)) for (p, k), c in raw['F16'].items()]
    W16 = np.round(16*pot['W']).astype(np.int64); assert (W16 == 16*pot['W']).all(); W4, W6 = (np.round(16*pot[k]).astype(np.int64) for k in ('W4', 'W6')); kin2 = np.round(2*pot['kin']).astype(np.int64)
    def hook(tb):
        n = len(names); sg = arb_poly([arb(tb['sc']), arb(tb['r'])]); pw = [arb_poly([1])]; pm = max([t[0] for x in X for t in x]+[2*m]); smax = up(arb(tb['sc']))+up(arb(tb['r'])); e = tb['rho0']*tb['w']*(1+1e-14); Y = tb['Y']; ya = np.array([sum(up(c) for c in q.coeffs()) for q in Y])
        for _ in range(pm): pw.append(pw[-1]*sg)
        xi = []; dx = []
        for x in X:
            q = arb_poly([0]); d = 0.
            for p, v, c, cf in x:
                t = pw[p]*c
                for i in v: t = t*Y[i]
                q = q+t; d += abs(cf)*smax**p*(sum(e[i]*(ya[j]+e[j]) for i, j in (v, v[::-1])) if len(v) == 2 else (e[v[0]] if v else 0.))
            xi.append(q); dx.append(d*(1+1e-12))
        nsub = 6; cells = [arb((2*j+1-nsub)/nsub, 1.0000001/nsub) for j in range(nsub)]; tq = sum((pw[p]*Y[i]*c for p, i, c in XT), arb_poly([0])); et = sum(float(abs(c).upper())*smax**p*e[i] for p, i, c in XT)*(1+1e-12)
        qs = []
        for th in cells:
            if not tq(th)+arb(0, et) > 0: return None                        # tau>0 (a>0), hence T=a tau>0 and t4=4+T+|F|^2>0
            x = [q(th)+arb(0, d) for q, d in zip(xi, dx)]; F = sum((x[i]*x[i] for i in RR), arb(0)); s2 = ipow(sg(th), 2*m)
            tt = 4*s2+F+(x[IA]*x[IT] if m == 0 else arb(0)); lo = tt.lower() if m == 0 else F.lower(); hi = tt.upper() if m == 0 else (4*s2+F+abs(x[IA]*x[IT])).upper()      # scaled t4
            if not lo > 0: return None
            qs.append((float(x[IH].abs_lower())**2/float(hi)*(1-1e-12), up(x[IH])**2/float(lo)*(1+1e-12)))
        out = dict(q=(min(a for a, _ in qs), max(b for _, b in qs)))
        if not need_mass(tb): return out
        c = np.array([float(q(arb(0)).mid()) for q in xi]); T = c[IA]*c[IT]; s2 = tb['sc']**(2*m); H = np.einsum('ijkl,k,l->ij', pot['W'], c, c, optimize=True)+pot['W4']*(4*s2+T+(c[RR]**2).sum())+pot['W6']*T; sk = np.sqrt(pot['kin']); lam, U = np.linalg.eigh(H/np.outer(sk, sk)); z = U[:, 0]/sk
        if rng is not None: z = rng.normal(size=len(z))
        z = np.round(z/abs(z).max()*1024).astype(np.int64); q = np.einsum('ijkl,i,j->kl', W16, z, z, optimize=False); c4 = int(z@W4@z); c6 = int(z@W6@z); kin = float(kin2@(z*z))/2*16
        q = q.copy(); q[RR, RR] += c4; q2 = q.astype(float); q2[IA, IT] += (c4+c6)/2; q2[IT, IA] += (c4+c6)/2; f = arb_poly([4*c4])*pw[2*m]; f = f+xi[IA]*xi[IT]*(c4+c6)
        for i in range(NR):
            if q[i].any(): f = f+xi[i]*sum((xi[j]*int(q[i, j]) for j in range(NR) if q[i, j]), arb_poly([0]))
        xa = np.array([sum(up(k) for k in p.coeffs()) for p in xi]); dv = np.array(dx); err = float((dv@abs(q2)@(2*xa+dv))*(1+1e-10)); worst = -1e300; wa = -1e300
        for th in cells:
            b = float((f(th)+arb(0, err)).upper()); b = b+abs(b)*1e-14 if b == b else float('inf')
            if not b < 0: worst = max(worst, b); wa = max(wa, b); continue
            sh = up(sg(th))**(2*m); worst = max(worst, b/kin/sh*(1-1e-12)); wa = max(wa, b/kin/(1 if m == 1 else up(sg(th))**2)*(1-1e-12))
        if rng is None and not worst < 0: return None
        out.update(m=worst, ma=wa, lam=lam[0]); return out
    return hook

# ------------------------------------------------------------------ 5. data and main
START = {}                                    # approximate flux numbers at a=5.0625 in the gauge used here; only a starting point for Newton's method
START[1] = dict(a=5.0625, al=-8.91386583993, f425=-13.8297083877, f435=-1.89211055462, f465=-6.05926886336, H125=-0.0700209753728, H135=14.4590072665, H156=0.0566443513394, H356=-0.26685552131, H256=0.0, H235=2.44932387074, H236=5.48480513994, F36=0.367382638623, F26=-13.2736534652, F23=0.0, F25=-0.306586850598, F35=1.68030363197, F15=-4.13737132316, F16=5.03655102511, F1346=-12.424152452, F1246=1.59071088829, F1234=6.69247036678, F1245=0.0, F1345=-0.218701085651, F2346=7.49395082319)
START[2] = dict(a=5.0625, al=-11.3939457367, f425=-11.5457700294, f435=-0.918053678508, f465=-4.30437359248, H125=3.5518287395, H135=-10.9109859317, H156=0.0217353663964, H356=-0.269757195123, H256=0.0, H235=6.4297976139, H236=25.3149112065, F36=4.03495510852, F26=8.7178080975, F23=0.0, F25=1.33130425717, F35=0.389716227154, F15=-25.0433103751, F16=7.51663092184, F1346=-9.28447166851, F1246=0.812160206606, F1234=5.15760345452, F1245=0.0, F1345=-1.32404119512, F2346=10.079703987)
START[3] = dict(a=5.0625, al=-11.2052728395, f425=38.517577232, f435=0.0, f465=14.6489156117, H125=0.0, H135=-11.9557252986, H156=2.78004385067, H356=-0.945118454039, H256=-0.106191243165, H235=5.23790401721, H236=-29.2460495744, F36=0.27728629602, F26=9.58906940693, F23=-3.41640207611, F25=1.18070891978, F35=-0.0042770296915, F15=28.990512238, F16=7.32795802464, F1346=37.8097212866, F1246=-0.0697525308757, F1234=-14.8172903979, F1245=0.0626364212294, F1345=-1.86644065622, F2346=10.3153488604)
PAPER = {1: dict(a=(2.779260622162**2+4.396367579008**2)**.5, T=25.656155980087, t4=489.009098348830), 3: dict(a=5.06, T=37.084249135406, t4=2800.323467009)}       # printed solutions: Section 4 (family 1) and Theorem 34 (family 3)
BOUND = {1: -2.82, 2: -2.89, 3: -2.97}; RANGE = {1: (0, .067), 2: (.541, .741), 3: (.290, .386)}      # what the paper states: mass^2/V for a^2>=10, and |C|^2/t4 = H236^2/t4
def equations(control=''):
    pot = potential(); one = Q({(): Fr(1)}); L = [pot['V']-one]+pot['V1']+pot['extra']; B, rows = independent(L); return pot, L, B, rows
def exact():
    pot, L, B, rows = equations(); inspan = lambda p, B=B: not reduce_(p, B); x = {n: var(n) for n in RAW}; sq = lambda p: p*p; c = lambda n: Q({(): Fr(n)}); F = sum((sq(x[RAW[i]]) for i in RR), Q())
    print('EXACT rank: polynomials %d, independent %d (25 flux numbers; one parameter a, two gauge angles)' % (len(L), len(rows)))
    fourL = pot['t4']-pot['T']-F-c(4); eq_al = x['a']*x['al']+sq(x['a'])+pot['T']-c(6); print('EXACT consequences: t4=4+T+|F2|^2+|F4|^2: %s; a al+a^2+a tau=6: %s; T=a tau: %s' % (inspan(fourL), inspan(eq_al), pot['T'] == x['a']*x['F16']))
    bad = potential(-1); Bb, rb = independent([bad['V']-c(1)]+bad['V1']+bad['extra']); both, _ = independent(rows+rb); print('EXACT control, O4 charge reversed: independent %d, together with the right equations %d (more than 22: different equations)' % (len(rb), len(both)))
    u = np.zeros(pot['N']); u[0] = 3; u[1:7] = -1; u[1+E4] = 1; Wu = np.einsum('ijkl,i,j->kl', pot['W'], u, u); v2 = quad(Wu)+pot['t4']*Fr(float(u@pot['W4']@u))+pot['T']*Fr(float(u@pot['W6']@u)); kin = float(pot['kin']@(u*u))
    print("EXACT direction u: V''(3u)=8(a^2-12) at every solution: %s; kinetic norm %g, so mass^2<=(a^2-12)/3: %s; control 8(a^2-13): %s" % (inspan(v2-(sq(x['a'])-c(12))*Fr(8)), kin, kin == 24, inspan(v2-(sq(x['a'])-c(13))*Fr(8))))
    q = comb_of(x); mnn = sq(q['P1'])+sq(q['P2'])-sq(q['r'])-sq(q['s'])-c(8)-sq(q['C1'])-sq(q['C2']); s4 = sq(q['C1'])+sq(q['C2'])+sq(x['al']+x['F2346'])+sq(q['r']+q['P1'])+sq(q['s']+q['P2'])+sq(q['h']+q['w'])+sq(q['cn']-q['tau'])+(sq(q['A1']+q['p1'])+sq(q['A2']+q['p2'])+sq(q['B1']+q['q1'])+sq(q['B2']+q['q2'])+sq(q['k1'])+sq(q['k2'])+sq(q['m1'])+sq(q['m2']))*h2
    print('EXACT for Proposition 36: |P|^2=|beta_n|^2+8+|c_perp|^2: %s; a^2=8+(sum of squares containing |beta_n+P|^2): %s; the same with the O4 charge reversed (control): %s' % (inspan(mnn), inspan(sq(x['a'])-c(8)-s4), inspan(sq(x['a'])-c(8)-s4, Bb)))
    ok = [len(rows) == 22, inspan(fourL) and inspan(eq_al) and pot['T'] == x['a']*x['F16'], inspan(v2-(sq(x['a'])-c(12))*Fr(8)) and kin == 24, inspan(mnn) and inspan(sq(x['a'])-c(8)-s4), len(rb) == 22 and len(both) > 22 and not inspan(sq(x['a'])-c(8)-s4, Bb) and not inspan(v2-(sq(x['a'])-c(13))*Fr(8))]
    return pot, rows, ok
def build(fam, kind, rows, pot, need, rng=None):
    names, raw, extra, coords, m, ex = chart(fam, kind); R = [r for r in (substitute(e, raw) for e in rows) if r]+extra; ops = 0
    if kind in ('low', 'inf'): R, ops = regularise(R)
    return dict(S=System(R, names), coords=coords, raw=raw, names=names, ops=ops, hook=make_hook(pot, names, raw, m, need, rng), kind=kind, ex=ex)
def raw_at(C, tb, s):
    y, e = at(tb, s); y = dict(zip(C['names'], [p+arb(0, float(b)) for p, b in zip(y, e)])); out = {}
    for n in RAW:
        v = arb(0)
        for (p, k), c in C['raw'][n].items():
            t = Aq(c)*(s**p if p else arb(1))
            for i in k: t = t*y[i]
            v = v+t
        out[n] = v
    return out
def find(tubes, s): return next((t for t in tubes if up((s-arb(t['sc']))/arb(t['r'])) <= 1), None)
def join(C1, t1, s1, C2, t2, s2):
    """solution of tube list t1 at s1 against t2 at s2 (same a)"""
    u1, u2 = find(t1, s1), find(t2, s2)
    if u1 is None or u2 is None: return False, float('inf'), 0.
    y = C2['coords'](raw_at(C1, u1, s1), s2); return inside([mid(p) for p in y], np.array([up(p-mid(p)) for p in y]), u2, s2)
def summary(tag, tubes, ok, rej, t0, f=lambda s: s):
    q = [t['info']['q'] for t in tubes]; print('%s: complete %s, tubes %d (refused %d), from a^2=%.10g to %.6g; largest existence radius %.1e, smallest uniqueness radius %.1e; T>0; h^2/t4 in [%.4f,%.4f]; cpu %.0f s' % (tag, ok, len(tubes), rej, f(tubes[0]['sc']), f(tubes[-1]['sc']+np.sign(tubes[-1]['sc']-tubes[0]['sc'])*tubes[-1]['r']), max(t['rho0'] for t in tubes), min(t['rho1'] for t in tubes), min(a for a, _ in q), max(b for _, b in q), time.process_time()-t0), flush=True)
def constpoly(v): return [arb_poly([mid(x)]) for x in v]
def main(fam, control='', part='both', budget=1500., ahi=60., tinf=1/32., dlo=2.**-6, tlow=.25):
    t0 = time.process_time(); pot, rows, _ = exact(); rng = np.random.default_rng(1) if control == 'random' else None; a0 = 5.0625; start = {n: arb(float(v)) for n, v in START[fam].items()}; res = {}; mass = []
    print('family %d control %s: exact part done, cpu %.1f s' % (fam, control or 'none', time.process_time()-t0), flush=True); big = lambda tb: tb['sc']+tb['r'] >= 10**.5; no = lambda tb: False; allw = lambda tb: True
    def run(kind, y, s0, s1, r, need, rows=rows): C = build(fam, kind, rows, pot, need, rng); t, ok, rej = march(C['S'], constpoly(y(C)), s0, s1, r, C['hook'], budget); return C, t, ok, rej
    if part != 'low':
        C, t, ok, rej = run('midI', lambda C: C['coords'](start, arb(a0)), a0, ahi, .02, allw); summary('MID up   family %d' % fam, t, ok, rej, t0, lambda s: s*s); res['I'] = (C, t, ok)
        if ok:
            tj = tinf; x = raw_at(C, find(t, 1/arb(tj)), 1/arb(tj)); D, u, o2, rj = run('inf', lambda D: D['coords'](x, arb(tj)), tj, 0., tj/50, allw)
            if u: summary('END 1/a=0 family %d (row operations %d)' % (fam, D['ops']), u, o2, rj, t0, lambda s: 1/s**2 if s > 0 else float('inf')); j = join(C, t, 1/arb(tj), D, u, arb(tj)); print('   joined to the main range at a=%g: %s (distance %.1e, uniqueness radius %.1e)' % (1/tj, *j)); res['E'] = (D, u, o2 and j[0])
    if part != 'high':
        rL = rows
        if control == 'const': rL = [r+Q({(): Fr(1, 64)}) if k == 0 else r for k, r in enumerate(rows)]
        g = fam % 3+1 if control == 'family' else fam; st = {n: arb(float(v)) for n, v in START[g].items()}; fam_ = fam
        def runL(kind, y, s0, s1, r, need): C = build(g, kind, rL, pot, need, rng); t, ok, rej = march(C['S'], constpoly(y(C)), s0, s1, r, C['hook'], budget); return C, t, ok, rej
        C, t, ok, rej = runL('midL', lambda C: C['coords'](st, arb(a0)), a0, (8+dlo)**.5, .02, big); summary('MID down family %d' % g, t, ok, rej, t0, lambda s: s*s); res['L'] = (C, t, ok)
        if ok:
            tj = tlow; aj = (8+arb(tj)**2).sqrt(); x = raw_at(C, find(t, aj), aj); D, u, o2, rj = runL('low', lambda D: D['coords'](x, arb(tj)), tj, 0., tj/50, no)
            if u: summary('END a^2=8 family %d (row operations %d)' % (g, D['ops']), u, o2, rj, t0, lambda s: 8+s*abs(s)); j = join(C, t, aj, D, u, arb(tj)); print('   joined to the main range at a^2=%.6g: %s (distance %.1e, uniqueness radius %.1e)' % (8+tj**2, *j)); res['F'] = (D, u, o2 and j[0])
    if 'I' in res and 'L' in res and res['I'][1] and res['L'][1]:
        j = join(res['L'][0], res['L'][1], arb(a0), res['I'][0], res['I'][1], arb(a0))
        res['J'] = j[0]; print('   the two halves joined at a=%g: %s (distance %.1e, uniqueness radius %.1e)' % (a0, *j))
        if fam in PAPER and not control:
            pp = PAPER[fam]; s = arb(pp['a']); k = 'I' if pp['a'] > a0 else 'L'; x = raw_at(res[k][0], find(res[k][1], s), s)
            if x: T = x['a']*x['F16']; t4 = 4+T+sum((x[RAW[i]]*x[RAW[i]] for i in RR), arb(0)); print('   printed solution at a^2=%.6f: T differs by %.1e, t4 by %.1e (relative)' % (pp['a']**2, abs(float(T)/pp['T']-1), abs(float(t4)/pp['t4']-1)))
    M = [(t['sc']**2, t['info']) for k in 'IL' if k in res for t in res[k][1] if 'm' in t['info']]+[(t['sc']**-2 if t['sc'] else 1e99, t['info']) for k in 'E' if k in res for t in res[k][1] if 'm' in t['info']]
    if M:
        i = max(M, key=lambda q: q[1]['m']); j = max(M, key=lambda q: q[1]['ma']); print("   V'' on a fixed rational direction per tube: mass^2 <= %.4f V on every tube that meets a^2>=10 (weakest near a^2=%.4g); mass^2/a^2 <= %.5f V (weakest near a^2=%.4g)" % (i[1]['m'], i[0], j[1]['ma'], j[0]))
        for lo, hi in ((10, 12), (12, 20), (20, 50), (50, 200), (200, 1e3)):
            z = [q[1]['m'] for q in M if lo*.9 <= q[0] <= hi*1.1]
            if z: print('      a^2 in [%g,%g]: %.3f' % (lo, hi, max(z)), end=';')
        print()
    q = [t['info']['q'] for k in 'ILEF' if k in res for t in res[k][1]]; n = sum(len(res[k][1]) for k in 'ILEF' if k in res); m = max([q[1]['m'] for q in M] or [9]); full = all(k in res and res[k][2] for k in 'IL') and res.get('J', False); ends = all(k in res and res[k][2] for k in 'EF')
    print("   family %d control %s: one curve over a^2 in [%.6g,%.6g]: %s; both end charts complete and joined, so all a^2 in (8,oo): %s; tubes %d; h^2/t4 in [%.4f,%.4f]; tachyon mass^2 <= %.4f V for a^2>=10: %s; cpu %.0f s" % (fam, control or 'none', 8+dlo, ahi**2, full, full and ends, n, min(a for a, _ in q), max(b for _, b in q), m, bool(m < 0), time.process_time()-t0), flush=True)
    return dict(J=bool(full and ends), q=(min(a for a, _ in q), max(b for _, b in q)), m=m)
if __name__ == '__main__':
    if sys.argv[1] == 'exact':
        ok = exact()[2]; print('RESULT second program, exact part: 22 independent equations: %s | t4, al and T as in the paper: %s | bound for a^2<=10: %s | two identities of Proposition 36: %s | controls differ: %s' % tuple(ok))
    elif sys.argv[1] == 'controls':
        r = {(F, k): main(F, k, 'high' if k == 'random' else 'both', 60.) for k in ('const', 'family', 'random') for F in (1, 2, 3)}
        print('RESULT second program, controls: one constant changed, not joined: %s | lower half of another family, not joined: %s | random directions, no negative bound: %s' % (not any(r[F, 'const']['J'] for F in (1, 2, 3)), not any(r[F, 'family']['J'] for F in (1, 2, 3)), all(r[F, 'random']['m'] > 0 for F in (1, 2, 3))))
    else:
        F = int(sys.argv[1]); r = main(F); lo, hi = RANGE[F]; ok = r['J']
        print('RESULT second program, family %d: one curve over all a^2 in (8,oo), T>0: %s | |C|^2/t4 in [%g,%g]: %s | mass^2 <= %g V for a^2>=10: %s' % (F, ok, lo, hi, ok and lo <= r['q'][0] and r['q'][1] <= hi, BOUND[F], ok and r['m'] <= BOUND[F]))
