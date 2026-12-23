# search for the critical point P355983403 of arXiv:2011.08542 (V = -35.5983403...) in the 22-scalar sector.
# usage: search.py MODE SEED SECONDS     MODE = near (from the neighbour P35598271 and from every point found near it) or random (restarts as in the paper)
# stops when both P355983403 and its supersymmetric neighbour P355983405 (needed as a control) are there.
# prints every critical point with |V + 35.5983| < 1e-3, writes point_<V>.npy for each, and target.npy for the wanted one
import sys, time, os, numpy as np, sector as s
mode, seed, tmax = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]); T0 = time.time(); rng = np.random.default_rng(seed)
SUSY = -2**(22/3)*7**(7/6)/(3*5**(5/3))                      # (4.1) of the paper: P355983405, supersymmetric, a different point
wanted = lambda V: 35.5983403 <= -V < 35.5983404            # the label is the truncated value
seen, near, tries, done = {}, [], 0, False
def note(r, how):
    global done
    V = r['V']; k = round(V, 8)
    if k in seen: seen[k] += 1; return
    seen[k] = 1
    if abs(V+35.5983) < 1e-3:
        m = np.sort(r['w'])*24*(-1.5/(V/s.U)); near.append(r)
        print('[%.0f] CRITICAL V = %.10f |grad| %.1e iterations %d from %s; %s' % (time.time()-T0, V, r['g'], r['it'], how, 'P355983403 (WANTED)' if wanted(V) else 'P355983405 (N=1)' if abs(V-SUSY) < 5e-9 else 'other'))
        print('     masses in the sector:', ' '.join('%.5f' % x for x in m+0.0), flush=True)
        np.save('point_%.9f.npy' % -V, s.glue(r['S']))
        if abs(V-SUSY) < 5e-9: np.save('susy.npy', s.glue(r['S']))
        if wanted(V): np.save('target.npy', s.glue(r['S']))
def soft(r):                                                  # follow the softest directions that are not gauge directions
    a = abs(r['w'])/abs(r['w']).max(); o = [i for i in np.argsort(a) if a[i] > 1e-6][:5]
    for d in (.004, .008, .015, .03, .06, .12, .25, .5):
        for i in o:
            for sg in (1, -1): yield r['S']@s.ex(sg*d*r['Q'][:, i]), 'soft mode %.4f, step %.2f' % (r['w'][i], sg*d)
def starts():
    k = 0
    if mode == 'near': note(s.newton(s.cutg(np.load('start_35598271.npy'))), 'file')
    while True:
        if k < len(near):                                     # a new point close in V: first follow its soft directions
            k += 1; yield from soft(near[k-1])
        elif mode == 'near':
            q = near[rng.integers(len(near))]; d = rng.choice([.03, .1, .2, .35, .5, .8]); v = rng.normal(size=s.n); yield q['S']@s.ex(d*v/np.linalg.norm(v)), 'random step %.2f from %.7f' % (d, q['V'])
        else: yield s.ex(rng.normal(size=s.n)*rng.choice([.15, .25, .4, .6])), 'random'
if __name__ == '__main__':
    print('sector', s.n, 'mode', mode, 'seed', seed, 'V of the N = 1 point %.10f' % SUSY, flush=True)
    for S, how in starts():
        done = os.path.exists('target.npy') and os.path.exists('susy.npy')          # another process in the same folder may have found them
        if done or time.time()-T0 > tmax: break
        tries += 1; r = s.newton(S)
        if r: note(r, how)
    print('RESULT', 'P355983403', 'FOUND' if os.path.exists('target.npy') else 'not found', ' P355983405', 'FOUND' if os.path.exists('susy.npy') else 'not found', 'tries', tries, 'distinct critical points', len(seen), 'seconds %.0f' % (time.time()-T0)); print(' '.join('%.6f:%d' % (v, c) for v, c in sorted(seen.items(), reverse=True)))
