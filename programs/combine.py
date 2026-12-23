#!/usr/bin/env python3
"""Reads all lines_<program>_*.txt files below the given folder. The last line is the logical AND of all parts of both programs; exit code 1 if anything is missing or failed.
Every line must carry the SHA-256 of the source file that lies next to this script. Files of several runs may be put together: a part that was only stopped (INCOMPLETE,
NO_RESULT) in one run counts if another run finished it; a part that FAILED once counts as failed."""
import sys, glob, re, os, hashlib
from run_job import PARTS
here = os.path.dirname(os.path.abspath(__file__)); ok = True
for name in ("first", "second"):
    sha = hashlib.sha256(open(os.path.join(here, name + ".cpp"), "rb").read()).hexdigest()
    L = [l.strip() for f in sorted(glob.glob(sys.argv[1] + "/**/lines_%s_*.txt" % name, recursive=True)) for l in open(f) if l.strip()]
    got = {}; info = {}; bad = []
    for l in L:
        m = re.match(r"LINE mode=(\w+) part=(\d+) of=(\d+) .*status=(\w+)", l); s = re.search(r" exit=(\d+) source=([0-9a-f]{64})$", l)
        if not m or not s or s[2] != sha: bad.append("line without the right source: " + l[:80]); continue
        key = (m[1], int(m[2]), int(m[3])); st = m[4]
        if st in ("CERTIFIED", "FAILED") and s[1] != ("0" if (st == "FAILED") == (m[1] == "control") else "1"): bad.append("exit code: " + l[:80])
        old = got.get(key)
        if old is None or old not in ("CERTIFIED", "FAILED") or (st == "FAILED" and old == "CERTIFIED"): got[key] = st; info[key] = l
    want = {("self", 0, 1): "CERTIFIED", ("points", 0, 1): "CERTIFIED", ("lemma", 0, 1): "CERTIFIED", ("control", 0, 1): "FAILED"}
    want.update({("three", p, 8): "CERTIFIED" for p in range(8)}); want.update({("main", p, PARTS): "CERTIFIED" for p in range(PARTS)})
    bad += [k for k in want if got.get(k) != want[k]] + [k for k in got if k not in want]
    for title, k in (("self test", "self"), ("50-digit comparison", "points"), ("two-variable lemma", "lemma"), ("control (must fail)", "control"), ("three-charge case", "three"), ("main case", "main")):
        w = [x for x in want if x[0] == k]; print("%-6s program, %-20s %3d of %3d parts as required" % (name, title, sum(got.get(x) == want[x] for x in w), len(w)))
    num = lambda k, l: float((re.search(r" %s=(\S+)" % k, l) or [0, "nan"])[1]); boxes = 0; least = float("inf")
    for mode in ("three", "main"): # every start box must have been finished in exactly one part
        W = [info[x] for x in want if x[0] == mode and x in info]; all_ = {num("starts", l) for l in W}; done = sum(num("finished", l) for l in W)
        if len(all_) != 1 or done != min(all_): bad.append("%s: %s start boxes finished, needed %s" % (mode, done, sorted(all_)))
        else: print("%-6s program, %-20s all %d start boxes finished" % (name, mode, done))
        boxes += sum(num("boxes", l) for l in W if num("boxes", l) == num("boxes", l)); least = min([least] + [num("smallest", l) for l in W])
    if not least > 0: bad.append("smallest bound")
    print("%-6s program: %d boxes, smallest certified lower bound %.3g, source %s%s" % (name, boxes, least, sha[:16], "" if not bad else "; missing or wrong: %d, first ones: %s" % (len(bad), bad[:6]))); ok = ok and not bad
print("RESULT ALL PARTS OF BOTH PROGRAMS CERTIFIED" if ok else "RESULT FAILED"); sys.exit(0 if ok else 1)
