# Quick checks before a long search: equations vanish at known solutions of random metrics, not at altered ones; the search returns to a known solution from nearby.
import time, numpy as np, tower as Tw, search as S, frame as Fr
bad = 0
for sym in (0, 1):
    for seed in (1, 2, 3):
        T, e, KK, tr = (Tw.manufactured_sym if sym else Tw.manufactured)(np.random.default_rng(1000 + seed), 3); z = np.concatenate([tr[:3], [np.log(tr[3])], tr[4:]])
        q = [S.residual(z, T, sg, KK if sym else None, 1 if sym else 2)[0] for sg in (1, -1)]; k = int(np.argmin([np.linalg.norm(v) for v in q])); n = np.linalg.norm(q[k]); m = S.residual(z*1.01, T, (1, -1)[k], KK if sym else None, 1 if sym else 2)[0]
        w = S.lm(z*1.02, T, (1, -1)[k], KK if sym else None, 1 if sym else 2, 15, time.time() + 60, 1e-7 if sym else 1e-5); ok = n < 1e-4 and np.linalg.norm(m) > 1e-3 and w is not None and np.abs(w[0] - z).max() < 1e-2; bad += not ok
        print('sym %d seed %d: residual at the known solution %.1e, at 1%% distance %.1e, search from 2%% distance ends at %.1e, distance %.1e -> %s' % (sym, seed, n, np.linalg.norm(m), w[1], np.abs(w[0] - z).max(), 'ok' if ok else 'FAIL'), flush=True)
print('RESULT selftest failures=%d' % bad); raise SystemExit(bad > 0)
