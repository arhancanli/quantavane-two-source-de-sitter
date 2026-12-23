#!/usr/bin/env python3
"""Compares the lower bounds of a program with values of h computed from the plain 81-term sum with 50 digits (module decimal, no other package).
usage: python3 check_points.py first|second     (the compiled program must be in this folder)
The program prints boxes from its own bisection tree, in turn for every form: `BOX form l1 h1 ... l6 h6 bound`. At points of the box (corners and inner points)
h, divided by the squares that belong to the form, must not be below the bound."""
import sys, subprocess, random, itertools, os
from decimal import Decimal as D, getcontext
getcontext().prec = 50; name = sys.argv[1]; assert name in ("first", "second"); os.chdir(os.path.dirname(os.path.abspath(__file__))); random.seed(5)
def cos(x):
    t = s = D(1); k = 0
    while abs(t) > D(10) ** -48: k += 2; t = -t * x * x / (k * (k - 1)); s += t
    return s
N = [n for n in itertools.product((-1, 0, 1), repeat=4) if next((k for k in n if k), 0) >= 0]  # one of n, -n
def h(p):
    a = p[:4]; A, B, C = -cos(p[4]), -cos(p[5]), cos(p[4] + p[5]); rho = {(0, 1): A, (2, 3): A, (0, 2): B, (1, 3): B, (0, 3): C, (1, 2): C}; s = D(0)
    for n in N:
        m = sum((a[i] * a[i] for i in range(4) if n[i]), D(0)) + 2 * sum(n[i] * n[j] * a[i] * a[j] * r for (i, j), r in rho.items() if n[i] and n[j]); z = sum(1 for k in n if k)
        s += (2 if z else 1) * (D(-1) / 2) ** z * (-m).exp()
    return s
last = (lambda f: {2: 0, 4: 1, 34: 2, 1: 4}[f]) if name == "first" else (lambda n: n)
mode = ["8"] if name == "first" else ["print"]; out = subprocess.run(["./" + name] + mode + ["0", "1", "60"], capture_output=True, text=True, check=True).stdout
points = bad = positive = 0; forms = {}; worst = D(0)
for l in out.splitlines():
    w = l.split(); assert w[0] == "BOX" and len(w) == 15; f = int(w[1]); lo = [D(float(x)) for x in w[2:14:2]]; hi = [D(float(x)) for x in w[3:14:2]]; b = float(w[14])
    if b != b or b == float("inf"): bad += 1; continue
    forms[f] = forms.get(f, 0) + 1; positive += b > 0
    for t in range(4):
        p = [(random.choice((u, v)) if t < 2 else u + (v - u) * D(random.random())) for u, v in zip(lo, hi)]; k = last(f)
        if any(p[i] == 0 for i in range(4 - k, 4)): continue
        v = h(p)
        for i in range(4 - k, 4): v /= p[i] * p[i]
        points += 1
        if b > float("-inf") and v < D(b): bad += 1; print("bound above the value:", l, [str(x)[:20] for x in p], str(v)[:20])
        if b > 0: worst = max(worst, D(b) / v)
ok = bad == 0 and points > 200 and positive > 10 and len(forms) == (4 if name == "first" else 5)
print("boxes per form %s, positive bounds %d, largest ratio bound/value %.6f" % (sorted(forms.items()), positive, worst))
print("LINE mode=points part=0 of=1 boxes=0 points=%d below=%d status=%s" % (points, bad, "CERTIFIED" if ok else "FAILED")); sys.exit(0 if ok else 1)
