# Last job: reads the output files of all slices (folder given as argument) and checks that every one of the 256 parts of every share is closed exactly once.
# usage: complete2.py DIR | complete2.py control        standard library only
import sys, os, re, tempfile, shutil
SHARES = ('a1_near1', 'a1_near2', 'a1_mid', 'a1n_near2', 'a1n_mid', 'a3_near1', 'a3_near2', 'a3_mid', 'a3n_near2', 'a3n_mid', 'a2_near1', 'a2_near2', 'a2_mid', 'c1_near1', 'c1_near2', 'c1_mid')
SLICES = {s: 20 if s == 'c1_near2' else 4 if s in ('c1_near1', 'c1_mid', 'a2_near2') else 1 for s in SHARES}
def check(d, say=print):
    left = []; closed = {s: [] for s in SHARES}
    for s in SHARES:
        for i in range(SLICES[s]):
            n = SLICES[s]; f = os.path.join(d, '%s_%d.txt' % (s, i))
            try: L = open(f).read().splitlines()
            except OSError: left.append('missing file %s %d' % (s, i)); continue
            r = [x for x in L if x.startswith('RESULT2')]; want = len(range(i, 256, n))
            if len(r) != 1 or not r[0].startswith('RESULT2 CLOSED %s slice %d of %d: %d of %d parts,' % (s, i, n, want, want)): left.append('%s %d: %s' % (s, i, r[:1]))
            for x in L:
                if x.startswith('LEFT2'): left.append(x[:80])
                m = re.match(r'CLOSED2 (\S+) part (\d+) of 256 ', x)
                if m and m.group(1) == s and int(m.group(2)) % n == i: closed[s].append(int(m.group(2)))
    for s in SHARES:
        if sorted(closed[s]) != list(range(256)): left.append('%s: %d parts closed, %d different' % (s, len(closed[s]), len(set(closed[s]))))
    for x in left[:30]: say('LEFT', x)
    say('shares %d, parts closed %d of %d, left %d' % (len(SHARES), sum(map(len, closed.values())), 256 * len(SHARES), len(left))); return not left
def control():
    def make(d):
        for s in SHARES:
            for i in range(SLICES[s]):
                k = range(i, 256, SLICES[s]); open(os.path.join(d, '%s_%d.txt' % (s, i)), 'w').write(''.join('CLOSED2 %s part %d of 256 boxes 1 seconds 0\n' % (s, a) for a in k) + 'RESULT2 CLOSED %s slice %d of %d: %d of %d parts, boxes 1\n' % (s, i, SLICES[s], len(k), len(k)))
    def edit(name, a, b):
        def g(d):
            p = os.path.join(d, name); t = open(p).read(); assert a in t; open(p, 'w').write(t.replace(a, b, 1))
        return g
    T = [('nothing', lambda d: None, True), ('a part is missing', edit('c1_near2_3.txt', 'CLOSED2 c1_near2 part 23 of 256 boxes 1 seconds 0\n', ''), False), ('a part is open', edit('a1_mid_0.txt', 'CLOSED2 a1_mid part 7 ', 'LEFT2 a1_mid part 7 '), False),
         ('a part is counted twice', edit('a1_mid_0.txt', 'part 7 of', 'part 8 of'), False), ('a file is missing', lambda d: os.remove(os.path.join(d, 'c1_near2_19.txt')), False), ('a slice did not close', edit('c1_near2_0.txt', 'RESULT2 CLOSED', 'RESULT2 LEFT'), False)]
    bad = 0
    for t, f, want in T:
        d = tempfile.mkdtemp(); make(d); f(d); got = check(d, lambda *x: None); shutil.rmtree(d); bad += got != want; print('%-28s %s' % (t, 'as it must be' if got == want else 'WRONG'))
    print('RESULT control', 'FAILED' if bad else 'PASSED'); return not bad
if __name__ == '__main__':
    if sys.argv[1:] == ['control']: sys.exit(not control())
    ok = control() and check(sys.argv[1]); print('RESULT COMPLETE: all shares closed' if ok else 'RESULT NOT COMPLETE'); sys.exit(not ok)
