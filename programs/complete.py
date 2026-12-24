# Last job: compares the lists of cells of both programs exactly and reads every RESULT line of the other jobs. Standard library only.
# usage: complete.py DIR      DIR contains cells_0..19.txt (first program), second_0..119.txt (second program)
#        complete.py control  complete artificial lists must pass, lists with one fault must be rejected
# "LEFT ..." = something is missing or open. End points are compared as numbers without any tolerance (they are printed with 17 digits).
import sys, os, re, tempfile, shutil
P1, P2, G0, G1 = 20, 120, 1111, 2500        # parts of the first and of the second program; base cells [i/100, (i+1)/100], G0 <= i < G1
def check(d, say=print):
    left = []
    def lines(name):
        try: return open(os.path.join(d, name)).read().splitlines()
        except OSError: left.append('file %s is missing' % name); return []
    def result(name, L):                   # the only RESULT line of a file
        r = [x for x in L if x.startswith('RESULT')]
        if len(r) != 1: left.append('%s: %d RESULT lines' % (name, len(r)))
        if any(x.lstrip().startswith('OPEN') for x in L): left.append('%s: OPEN lines' % name)
        return r[0] if len(r) == 1 else ''
    first = []; base = {}
    for p in range(P1):
        name = 'cells_%d.txt' % p; L = lines(name); r = result(name, L); want = len(range(p, G1 - G0, P1))
        if not r.startswith('RESULT part %d of %d ALL CERTIFIED (%d of %d base cells here, 0 open;' % (p, P1, want, G1 - G0)): left.append('%s: %s' % (name, r[:80] or 'no result'))
        for x in L:
            w = x.split()
            if w and w[0] == 'CELL':
                if w[-1] != 'OK': left.append('%s: line without OK' % name); continue
                a, b = float(w[1]), float(w[2]); first.append((a, b)); i = int(a * 100 + 1e-9)
                if not (i / 100.0 <= a < b <= (i + 1) / 100.0 and (i - G0) % P1 == p): left.append('%s: cell %.17g %.17g is not in this part' % (name, a, b))
                base.setdefault(i, []).append((a, b))
    for i in range(G0, G1):                # every base cell: its pieces join exactly from i/100 to (i+1)/100
        c = sorted(base.pop(i, [])); ok = bool(c) and c[0][0] == i / 100.0 and c[-1][1] == (i + 1) / 100.0 and all(c[k][1] == c[k + 1][0] for k in range(len(c) - 1))
        if not ok: left.append('first program: base cell %.2f %.2f' % (i / 100.0, (i + 1) / 100.0))
    if base: left.append('first program: %d cells outside of the range' % len(base))
    second = []; total = 0
    for p in range(P2):
        name = 'second_%d.txt' % p; L = lines(name); r = result(name, L); m = re.match(r'RESULT ALL CERTIFIED part (\d+) of (\d+), (\d+) of (\d+) cells ', r)
        D = [tuple(float(t) for t in x.split()[1:3]) for x in L if x.startswith('DONE ')]; second += D
        if not (m and [int(t) for t in m.groups()] == [p, P2, len(D), len(first)]): left.append('%s: %s' % (name, r[:80] or 'no result'))
    if sorted(first) != sorted(second): left.append('the lists differ: %d cells only in the first, %d only in the second program, %d / %d in all' % (len(set(first) - set(second)), len(set(second) - set(first)), len(first), len(second)))
    if len(set(first)) != len(first): left.append('a cell appears twice')
    for x in left[:25]: say('LEFT ' + x)
    say('COMPLETE cells: %d base cells from %.2f to %.2f, %d pieces of the first and %d of the second program; left open: %d' % (G1 - G0, G0 / 100.0, G1 / 100.0, len(first), len(second), len(left)))
    return not left
def artificial(d):
    cells = []
    for p in range(P1):
        out = []
        for i in range(G0 + p, G1, P1):
            a, b = i / 100.0, (i + 1) / 100.0; cut = [a, .5 * (a + b), b] if i % 50 == 0 else [a, b]
            for x, y in zip(cut, cut[1:]): out.append('CELL %.17g %.17g curve 0 w 0 OK' % (x, y)); cells.append((x, y))
        n = len(range(G0 + p, G1, P1)); out.append('RESULT part %d of %d ALL CERTIFIED (%d of %d base cells here, 0 open; x)' % (p, P1, n, G1 - G0)); open(os.path.join(d, 'cells_%d.txt' % p), 'w').write('\n'.join(out) + '\n')
    cells.sort()
    for p in range(P2): s = cells[p::P2]; open(os.path.join(d, 'second_%d.txt' % p), 'w').write(''.join('DONE %.17g %.17g\n' % c for c in s) + 'RESULT ALL CERTIFIED part %d of %d, %d of %d cells (x)\n' % (p, P2, len(s), len(cells)))
def control():
    def edit(name, f):
        def g(d):
            with open(os.path.join(d, name)) as h: s = h.read()
            with open(os.path.join(d, name), 'w') as h: h.write(f(s))
        return g
    drop = lambda s: s.split('\n', 1)[1]; faults = [('nothing', None, True), ('a cell of the first program is missing', edit('cells_3.txt', drop), False), ('a cell of the second program is missing', edit('second_7.txt', drop), False),
        ('an end point is moved by 1e-15', edit('cells_0.txt', lambda s: s.replace('CELL 11.109999999999999 11.119999999999999', 'CELL 11.109999999999999 11.119999999999997')), False), ('a file is missing', lambda d: os.remove(os.path.join(d, 'second_59.txt')), False),
        ('OPEN line', edit('cells_5.txt', lambda s: 'OPEN 11.16 11.17 x\n' + s), False), ('a failed job', edit('second_9.txt', lambda s: s.replace('ALL CERTIFIED', 'NOT CERTIFIED')), False)]
    bad = 0
    for text, f, want in faults:
        d = tempfile.mkdtemp(); artificial(d)
        if f: f(d)
        got = check(d, lambda x: None); shutil.rmtree(d); bad += got != want; print('%-45s %s' % (text, 'as it must be' if got == want else 'WRONG'))
    print('RESULT complete control', 'FAILED' if bad else 'PASSED'); return 1 if bad else 0
if __name__ == '__main__':
    if len(sys.argv) != 2: print('RESULT no command'); sys.exit(2)
    if sys.argv[1] == 'control': sys.exit(control())
    ok = check(sys.argv[1]); print('RESULT complete', 'PASSED' if ok else 'OPEN'); sys.exit(0 if ok else 1)
