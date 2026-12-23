#!/usr/bin/env python3
"""Compiles one of the two programs and runs its share of the parts.
usage: python3 run_job.py first|second JOB JOBS     (JOB = 0 .. JOBS-1)
The main computation has PARTS parts; job j runs the parts p with p % JOBS == j. Job 0 also runs the self test, the comparison with 50-digit sums, the two-variable
lemma, the three-charge case and the control. All LINE lines go to the file lines_<program>_<JOB>.txt, each with the SHA-256 of the source. Exit code 0 only if
everything in this job is as it must be. After TOTAL seconds the job stops by itself and still writes its file; what is missing can be repeated later (combine.py)."""
import subprocess, sys, os, hashlib, time
from multiprocessing.pool import ThreadPool
PARTS = 960; TOTAL = 19200
def main():
    name, job, jobs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); assert name in ("first", "second") and 0 <= job < jobs
    os.chdir(os.path.dirname(os.path.abspath(__file__))); t0 = time.time()
    cmd = ["g++", "-O3", "-march=native", "-std=c++17", "first.cpp", "-o", "first"] if name == "first" else ["g++", "-O2", "-std=c++17", "second.cpp", "-lflint", "-lgmp", "-o", "second"]
    subprocess.check_call(cmd); sha = hashlib.sha256(open(name + ".cpp", "rb").read()).hexdigest(); print("source sha256", sha)
    print(subprocess.run(["g++", "--version"], capture_output=True, text=True).stdout.splitlines()[0], flush=True)
    M = dict(main="0", three="1", control="2", lemma="5", self="9") if name == "first" else dict((k, k) for k in ("main", "three", "control", "lemma", "self"))
    def run(a):
        mode, part, of = a; left = int(TOTAL - (time.time() - t0)); lines = []; code = 9
        if left > 20:
            r = subprocess.run([sys.executable, "check_points.py", name] if mode == "points" else ["./" + name, M[mode], str(part), str(of), str(left)], capture_output=True, text=True); code = r.returncode
            lines = [l for l in r.stdout.splitlines() if l.startswith("LINE ")]; other = [l for l in r.stdout.splitlines() if not l.startswith("LINE ")]
            if other and (mode in ("self", "points") or code): print("\n".join(other), flush=True)
        line = lines[0] if len(lines) == 1 else "LINE mode=%s part=%s of=%s status=NO_RESULT" % (mode, part, of)
        line += " exit=%d source=%s" % (code, sha); print(line[:line.rindex(" source=")], flush=True); return code == 0 and len(lines) == 1, line
    todo = ([("self", 0, 1), ("points", 0, 1), ("lemma", 0, 1), ("control", 0, 1)] + [("three", p, 8) for p in range(8)] if job == 0 else []) + [("main", p, PARTS) for p in range(PARTS) if p % jobs == job]
    with ThreadPool(os.cpu_count()) as pool: res = pool.map(run, todo, chunksize=1)
    open("lines_%s_%d.txt" % (name, job), "w").write("\n".join(l for _, l in res) + "\n"); ok = all(g for g, _ in res)
    print("job %d of %d of the %s program: %d calls, %.0f s: %s" % (job, jobs, name, len(res), time.time() - t0, "AS REQUIRED" if ok else "NOT AS REQUIRED")); return 0 if ok else 1
if __name__ == "__main__": sys.exit(main())
