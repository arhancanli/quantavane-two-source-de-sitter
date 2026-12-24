# Joins the lists of cells of interval-tests-86b with those of interval-tests-87 and checks exactly that both programs cover 0.2 <= m r_h <= 0.3 without a gap. Standard library only.
# usage: complete_all.py some DIR87 LIST          the base cells of LIST are certified by both programs of the run 87
#        complete_all.py join DIR86 DIR87 LIST    the whole range: base cells of LIST from the run 87, all others from the run 86b
#        complete_all.py open DIR86               prints the base cells that the run 86b left open: they belong into LIST
#        complete_all.py control                  artificial lists: complete ones must pass, lists with one fault must be rejected
# DIR86: cells_0..19.txt (first program), second_0..119.txt (second program). DIR87: first_N.txt, second_N.txt for every N of LIST. LIST: one number N a line, for the base cell [N/100, (N+1)/100].
# rho = 1/(m r_h)^2. A piece counts only if the first program printed CELL ... OK and the second program printed DONE for the same two end points (17 digits, compared without any tolerance).
# Everything else in the files must be explained: an open piece or a piece that the second program did not finish is allowed only inside a base cell of LIST. "LEFT ..." = something is missing or open.
import sys, os, re, math, tempfile, shutil
from fractions import Fraction
P1, P2, G0, G1 = 20, 120, 1111, 2500       # as in 86b: parts of the first and of the second program; base cells [i/100, (i+1)/100], G0 <= i < G1
def read(d, name, left):                   # lines of a file and its only RESULT line
    try: L = open(os.path.join(d, name)).read().splitlines()
    except OSError: left.append('file %s is missing' % name); return [], ''
    r = [x for x in L if x.startswith('RESULT')]
    if len(r) != 1: left.append('%s: %d RESULT lines' % (name, len(r)))
    return L, r[0] if len(r) == 1 else ''
def pairs(L, word): return [(float(w[1]), float(w[2])) for w in (x.split() for x in L) if len(w) > 2 and w[0] == word]
def certified(L, name, left):              # pieces of the first program
    if any(x.startswith('CELL ') and x.split()[-1] != 'OK' for x in L): left.append('%s: CELL line without OK' % name)
    return pairs(L, 'CELL')
def base(p):                               # number of the base cell that contains the piece, or None
    i = int(p[0] * 100 + 1e-9); return i if i / 100.0 <= p[0] < p[1] <= (i + 1) / 100.0 else None
def joined(c, a, b):                       # the pieces join exactly from a to b
    c = sorted(c); return bool(c) and c[0][0] == a and c[-1][1] == b and all(x[1] == y[0] for x, y in zip(c, c[1:]))
def listed(name, left):
    N = [int(x) for x in open(name).read().split()]
    if not N or len(set(N)) != len(N) or not all(G0 <= i < G1 for i in N): left.append('the list of base cells is empty, has a number twice or a number outside of the range')
    return N
def run87(d, N, left):                     # base cell -> pieces certified by both programs
    good = {}
    for i in N:
        n1, n2 = 'first_%d.txt' % i, 'second_%d.txt' % i; L, r = read(d, n1, left); A = certified(L, n1, left); M, s = read(d, n2, left); B = pairs(M, 'DONE')
        if not re.match(r'RESULT cell \S+ \S+ CERTIFIED \(%d pieces, ' % len(A), r) or pairs([r[7:]], 'cell') != [(i / 100.0, (i + 1) / 100.0)] or any(x.lstrip().startswith('OPEN') for x in L): left.append('%s: %s' % (n1, r[:80] or 'no result'))
        if not s.startswith('RESULT ALL CERTIFIED part 0 of 1, %d of %d cells ' % (len(A), len(A))) or any(x.lstrip().startswith('OPEN') for x in M): left.append('%s: %s' % (n2, s[:80] or 'no result'))
        if sorted(A) != sorted(B): left.append('base cell %d: the lists of the two programs differ' % i)
        if not joined(A, i / 100.0, (i + 1) / 100.0): left.append('base cell %d: the pieces do not join from %.2f to %.2f' % (i, i / 100.0, (i + 1) / 100.0))
        good[i] = [p for p in A if p in B]
    return good
def run86(d, N, left, say):                # base cell (not in N) -> pieces certified by both programs; and all base cells that must be repeated
    first, replaced = [], set(N); opened = set(); unfinished = set()
    for p in range(P1):
        name = 'cells_%d.txt' % p; L, r = read(d, name, left); A = certified(L, name, left); O = set(map(base, pairs([x.strip() for x in L], 'OPEN'))); n = len(range(p, G1 - G0, P1)); first += A; opened |= O
        if len(O) != sum(1 for _ in O if _ is not None) or not O <= replaced: left.append('%s: open pieces in base cells that were not run again: %s' % (name, sorted(str(x) for x in O - replaced)))
        if not r.startswith('RESULT part %d of %d %s (%d of %d base cells here, %d open;' % (p, P1, 'NOT CERTIFIED' if O else 'ALL CERTIFIED', n, G1 - G0, len(O))): left.append('%s: %s' % (name, r[:90] or 'no result'))
        if any(base(x) is None or (base(x) - G0) % P1 != p for x in A): left.append('%s: a piece of another part' % name)
    if len(set(first)) != len(first): left.append('86b: a piece appears twice')
    first.sort(); both = set()
    for p in range(P2):
        name = 'second_%d.txt' % p; L, r = read(d, name, left); D = pairs(L, 'DONE'); want = first[p::P2]; missing = set(want) - set(D); both |= set(D) & set(want)
        unfinished |= set(map(base, missing)) if r else set()
        m = re.match(r'RESULT (ALL|NOT) CERTIFIED part (\d+) of (\d+), (\d+) of (\d+) cells \(', r)
        if not m or [int(t) for t in m.groups()[1:]] != [p, P2, len(want), len(first)]: left.append('%s: %s' % (name, r[:90] or 'no result')); continue
        if set(D) - set(want) or len(D) != len(set(D)): left.append('%s: pieces that do not belong to this part' % name)
        if any(base(x) not in replaced for x in missing): left.append('%s: %d pieces are not finished in base cells that were not run again' % (name, sum(base(x) not in replaced for x in missing)))
        note = re.search(r', open: (.*)\)$', r)       # 86b reports its own gap as "open: covering" in every part; more is allowed only together with unfinished pieces
        if (m.group(1) == 'ALL') != (note is None) or (m.group(1) == 'ALL' and missing) or (m.group(1) == 'NOT' and not missing and not (note.group(1) == 'covering' and opened)): left.append('%s: %s' % (name, r[-90:]))
    say('86b: open base cells of the first program: %s; pieces %d, certified by both programs %d' % (', '.join('%.2f' % (i / 100.0) for i in sorted(x for x in opened if x is not None)) or 'none', len(first), len(both)))
    good = {}
    for x in first:
        if x in both and base(x) not in replaced: good.setdefault(base(x), []).append(x)
    return good, sorted(x for x in opened | unfinished if x is not None)
def finish(left, text, say):
    for x in left[:25]: say('LEFT ' + x)
    say('%s; left open: %d' % (text, len(left))); return not left
def some(d87, lst, say=print):
    left = []; N = sorted(listed(lst, left)); good = run87(d87, N, left); c = sorted(x for v in good.values() for x in v); runs = []
    for a, b in c:
        if runs and runs[-1][1] == a: runs[-1][1] = b
        else: runs.append([a, b])
    return finish(left, 'COMPLETE base cells: %d, pieces: %d; rho covered by both programs: %s' % (len(N), len(c), ', '.join('[%.12g, %.12g]' % tuple(x) for x in runs) or 'nothing'), say)
def join(d86, d87, lst, say=print):
    left = []; N = listed(lst, left); good = run87(d87, N, left); old, need = run86(d86, N, left, say); good.update(old); c = sorted(x for v in good.values() for x in v)
    for i in range(G0, G1):
        if not joined(good.get(i, []), i / 100.0, (i + 1) / 100.0): left.append('base cell %.2f %.2f is not covered by both programs' % (i / 100.0, (i + 1) / 100.0))
    if not joined(c, G0 / 100.0, G1 / 100.0): left.append('the pieces do not join from %.2f to %.2f' % (G0 / 100.0, G1 / 100.0))
    # 0.2 <= m r_h <= 0.3 is 100/9 <= rho <= 25; the end points are compared as rational numbers
    if not (c and Fraction(c[0][0]) <= 1 / Fraction(3, 10) ** 2 and Fraction(c[-1][1]) >= 1 / Fraction(1, 5) ** 2): left.append('the ends 100/9 and 25 are not covered')
    return finish(left, 'COMPLETE rho from %s to %s: %d base cells, %d of them from the run 87, %d pieces, each certified by both programs' % (('%.12g' % c[0][0], '%.12g' % c[-1][1], len(good), len(N), len(c)) if c else ('-', '-', 0, 0, 0)), say)
def still_open(d86, say=print):
    left = []; good, need = run86(d86, range(G0, G1), left, say); say('base cells to repeat (lines for cells.txt): ' + (' '.join(map(str, need)) or 'none')); finish(left, 'COMPLETE list only if nothing is left out', say); return need, not left
# artificial lists: 86b with the open base cell 2407 (some of its pieces are certified) and the run 87 with 2406, 2407, 2408
def artificial(d):
    a86, a87 = os.path.join(d, 'a'), os.path.join(d, 'b'); os.mkdir(a86); os.mkdir(a87); cells = []; put = lambda dd, name, L: open(os.path.join(dd, name), 'w').write('\n'.join(L) + '\n'); C = 'CELL %.17g %.17g curve 0 w 0 OK'
    for p in range(P1):
        out = []
        for i in range(G0 + p, G1, P1):
            a, b = i / 100.0, (i + 1) / 100.0; m = .5 * (a + b); cut = [(a, m), (m, b)] if i % 50 == 0 else [(a, b)]
            if i == 2407: cut = [(a, m)]; out.append('OPEN %.17g %.17g strip passed, outside open ' % (m, b))
            out += [C % x for x in cut]; cells += cut
        n = len(range(G0 + p, G1, P1)); k = (2407 - G0) % P1 == p; out.append('RESULT part %d of %d %s (%d of %d base cells here, %d open; x)' % (p, P1, 'NOT CERTIFIED' if k else 'ALL CERTIFIED', n, G1 - G0, k)); put(a86, 'cells_%d.txt' % p, out)
    cells.sort()
    for p in range(P2): s = cells[p::P2]; put(a86, 'second_%d.txt' % p, ['DONE %.17g %.17g' % c for c in s] + ['RESULT NOT CERTIFIED part %d of %d, %d of %d cells (x, open: covering)' % (p, P2, len(s), len(cells))])
    for i in (2406, 2407, 2408):
        a, b = i / 100.0, (i + 1) / 100.0; m = .5 * (a + b); cut = [(a, m), (m, b)] if i == 2407 else [(a, b)]
        put(a87, 'first_%d.txt' % i, [C % c for c in cut] + ['RESULT cell %.2f %.2f CERTIFIED (%d pieces, x)' % (a, b, len(cut))]); put(a87, 'second_%d.txt' % i, ['DONE %.17g %.17g' % c for c in cut] + ['RESULT ALL CERTIFIED part 0 of 1, %d of %d cells (x)' % (len(cut), len(cut))])
    put(d, 'list.txt', ['2406', '2407', '2408']); return a86, a87, os.path.join(d, 'list.txt')
def control():
    def edit(name, f):
        def g(d):
            with open(os.path.join(d, name)) as h: s = h.read()
            t = f(s); assert t != s, name
            with open(os.path.join(d, name), 'w') as h: h.write(t)
        return g
    def shorter(i):                        # base cell i of 86b ends one digit of the last place too early, in the lists of both programs
        old, new = ('%.17g %.17g' % (i / 100.0, x) for x in ((i + 1) / 100.0, math.nextafter((i + 1) / 100.0, 0)))
        def g(d):
            n = 0
            for name in os.listdir(os.path.join(d, 'a')):
                q = os.path.join(d, 'a', name); s = open(q).read(); n += s.count(old)
                if old in s: open(q, 'w').write(s.replace(old, new))
            assert n == 2
        return g
    drop = lambda s: s.split('\n', 1)[1]; ends = lambda i: '%.17g %.17g' % (i / 100.0, (i + 1) / 100.0)
    faults = [('nothing is wrong', None, True), ('86b: a piece of the first program is missing', edit('a/cells_3.txt', drop), False), ('86b: a piece of the second program is missing', edit('a/second_7.txt', drop), False),
        ('86b: another base cell is open', edit('a/cells_5.txt', lambda s: s.replace('CELL ' + ends(1116) + ' curve 0 w 0 OK', 'OPEN ' + ends(1116) + ' x').replace('ALL CERTIFIED', 'NOT CERTIFIED').replace(', 0 open', ', 1 open')), False),
        ('86b: an end point is moved by one digit of the last place in both lists', shorter(1301), False), ('86b: a file is missing', lambda d: os.remove(os.path.join(d, 'a/second_59.txt')), False), ('86b: a part was stopped (no RESULT line)', edit('a/cells_9.txt', lambda s: s.replace('RESULT', 'x')), False),
        ('86b: something else is open in the second program', edit('a/second_9.txt', lambda s: s.replace('open: covering', 'open: covering; box rho 12 12.01 v 0 1')), False),
        ('87: the repeated base cell is not certified', edit('b/first_2407.txt', lambda s: s.replace(' CERTIFIED', ' NOT CERTIFIED')), False), ('87: half of the repeated base cell is missing in both lists', lambda d: [edit('b/first_2407.txt', lambda s: drop(s).replace('(2 pieces', '(1 pieces'))(d), edit('b/second_2407.txt', lambda s: drop(s).replace('2 of 2', '1 of 1'))(d)], False),
        ('87: the second program did not finish the repeated base cell', edit('b/second_2407.txt', drop), False), ('87: the lists of the two programs differ', edit('b/second_2407.txt', lambda s: s.replace('24.079999999999998', '24.079999999999995')), False), ('87: a file is missing', lambda d: os.remove(os.path.join(d, 'b/first_2408.txt')), False),
        ('the open base cell is not in the list', edit('list.txt', lambda s: s.replace('2407\n', '')), False), ('the list has a number outside of the range', edit('list.txt', lambda s: s + '2500\n'), False)]
    bad = 0
    for text, f, want in faults:
        d = tempfile.mkdtemp(); a, b, l = artificial(d)
        if f: f(d)
        got = join(a, b, l, lambda x: None) and still_open(a, lambda x: None) == ([2407], True); shutil.rmtree(d); bad += got != want; print('%-70s %s' % (text, 'as it must be' if got == want else 'WRONG'))
    print('RESULT join control %s (%d controls, %d wrong)' % ('OPEN' if bad else 'PASSED', len(faults), bad)); return 1 if bad else 0
if __name__ == '__main__':
    v = sys.argv[1:]
    if v == ['control']: sys.exit(control())
    if len(v) == 3 and v[0] == 'some': ok = some(*v[1:]); print('RESULT base cells of the list', 'PASSED' if ok else 'OPEN'); sys.exit(0 if ok else 1)
    if len(v) == 4 and v[0] == 'join': ok = join(*v[1:]); print('RESULT 0.2 <= m r_h <= 0.3 covered by both programs:', 'PASSED' if ok else 'OPEN'); sys.exit(0 if ok else 1)
    if len(v) == 2 and v[0] == 'open': need, ok = still_open(v[1]); print('RESULT list of open base cells', 'PASSED' if ok else 'OPEN'); sys.exit(0 if ok else 1)
    print('RESULT no command'); sys.exit(2)
