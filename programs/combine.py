#!/usr/bin/env python3
"""Reads all lines_<program>_*.txt files below the given folder. The last line is the logical AND of all parts of both programs; exit code 1 if anything is missing or failed."""
import sys, glob, re
PARTS = 240; ok = True
for name in ("first", "second"):
    L = [l.strip() for f in sorted(glob.glob(sys.argv[1] + "/**/lines_%s_*.txt" % name, recursive=True)) for l in open(f) if l.strip()]
    got = {}; boxes = 0; least = float("inf")
    for l in L:
        m = re.match(r"LINE mode=(\w+) part=(\d+) of=(\d+) .*status=(\w+)", l)
        if not m: ok = False; print(name, "cannot read:", l); continue
        key = (m[1], int(m[2]), int(m[3])); assert key not in got, key; got[key] = m[4]; b = re.search(r"boxes=(\d+)", l); q = re.search(r"smallest=(\S+)", l)
        if m[1] in ("main", "three"): boxes += int(b[1]) if b else 0; least = min(least, float(q[1])) if q else least
    want = {("self", 0, 1): "CERTIFIED", ("lemma", 0, 1): "CERTIFIED", ("control", 0, 1): "FAILED"}; want.update({("three", p, 8): "CERTIFIED" for p in range(8)}); want.update({("main", p, PARTS): "CERTIFIED" for p in range(PARTS)})
    bad = [k for k in want if got.get(k) != want[k]] + [k for k in got if k not in want]
    for title, k in (("self test", "self"), ("two-variable lemma", "lemma"), ("control (must fail)", "control"), ("three-charge case", "three"), ("main case", "main")):
        w = [x for x in want if x[0] == k]; print("%-6s program, %-20s %3d of %3d parts as required" % (name, title, sum(got.get(x) == want[x] for x in w), len(w)))
    print("%-6s program: %d boxes, smallest certified lower bound %.3g%s" % (name, boxes, least, "" if not bad else "; missing or wrong: " + str(bad[:6]))); ok = ok and not bad
print("RESULT ALL PARTS OF BOTH PROGRAMS CERTIFIED" if ok else "RESULT FAILED"); sys.exit(0 if ok else 1)
