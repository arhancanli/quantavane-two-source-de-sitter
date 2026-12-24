"""Interval test: the parts of check5.py that test single records are the same as in the earlier run (syntax trees without comments).
usage: same.py OLD NEW"""
import ast,sys
SKIP={'cover','main','test'}
def parts(f):
    T=ast.parse(open(f).read())
    for n in ast.walk(T):
        if isinstance(n,(ast.Module,ast.FunctionDef,ast.ClassDef)) and n.body and isinstance(n.body[0],ast.Expr) and isinstance(n.body[0].value,ast.Constant) and isinstance(n.body[0].value.value,str): n.body=n.body[1:] or [ast.Pass()]
    return {getattr(n,'name',None) or ast.dump(n):ast.dump(n) for n in T.body}
a,b=parts(sys.argv[1]),parts(sys.argv[2]); bad=[k[:80] for k,v in a.items() if k not in SKIP and b.get(k)!=v]
print('parts of the old program %d, new parts:'%len(a),sorted(k[:40] for k in b if k not in a)); print('RESULT same','PASSED' if a and not bad else 'FAILED: %s'%bad); sys.exit(bool(bad) or not a)
