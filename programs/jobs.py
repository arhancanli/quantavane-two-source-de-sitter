"""jobs.py BLOCK HOURS: four processes of one block of the search. Every file in out/ is resumable (finished runs are counted)."""
import sys, subprocess
b, h = int(sys.argv[1]), sys.argv[2]; P = []
for i in range(4):
    s = 4 * b + i
    if b < 8:       # one surface, all large odd m: straight edges (even i) and twisted edges (odd i)
        a = ["search_g.py", str(s), h, str([1.0, 2.0, 3.0, 4.0][(b // 2) % 4]), str(i % 2)]
    else:           # five parties, eleven parameters
        a = ["search.py", str(s), h, ["q", "ratio"][i % 2], str([0.9, 0.97, 0.99, 0.995][(b // 2) % 4])]
    P.append(subprocess.Popen([sys.executable, "-u"] + a))
sys.exit(max(p.wait() for p in P))
