"""Changed inputs that have to be rejected.  Each control passes only if the changed computation does NOT pass.
1. Class A2+2A1 with a node set of type A3+A1 (this mistake was made in an earlier version).   2. The same for the second program.
3. Classes A4 and A3+A1 without the quadratic constraint."""
import contextlib, io, time
import classes_complete as cc, second_solver as ss, e6
T0 = time.time(); ok = []
def quiet(f):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf): r = f()
    return r, buf.getvalue()
def say(t, c): ok.append(bool(c)); print('%s: %s  (%.1f s)' % (t, 'rejected, as it should be' if c else 'ACCEPTED: FAILED', time.time() - T0), flush=True)
wrong = e6.nodes_of_type('A3+A1'); r, out = quiet(lambda: cc.run('A2+2A1', wrong)); say('1. class A2+2A1 with the node set %s of type %s' % (wrong, e6.dynkin_type(wrong)), r is False and 'has type A3+A1' in out)
keep = ss.NODES['A2+2A1']; ss.NODES['A2+2A1'] = [1, 2, 4, 5]
try: quiet(lambda: ss.run('A2+2A1')); say('2. second program, node set [1, 2, 4, 5]', False)
except AssertionError as err: say('2. second program, node set [1, 2, 4, 5] (%s)' % err, 'A3+A1' in str(err))
ss.NODES['A2+2A1'] = keep; orig = cc.Sector
def changed(f):
    class S(orig):
        def __init__(self, nodes, seed=1): super().__init__(nodes, seed); self.eqs = f(self)
    return S
for name in ('A4', 'A3+A1'):
    cc.Sector = changed(lambda s: []); r, out = quiet(lambda: cc.run(name)); say('3. class %s without the quadratic constraint' % name, r is False and 'FAILED' in out)
cc.Sector = orig; r, out = quiet(lambda: cc.run('A4')); print('   unchanged class A4 is accepted: %s' % r); ok.append(r is True)
print('RESULT ALL CHECKS PASSED' if all(ok) else 'RESULT NOT PASSED'); raise SystemExit(0 if all(ok) else 1)
