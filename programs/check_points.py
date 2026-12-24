# Compares new enclosures of g(p) and g'(p) with the stored ones. All programs must have certified F > 0 at all their points.
# usage: check_points.py stored_values.txt points|any new_output ...
#   points: file with the labels that must be there (output of points.py); "any": no list
# One line that begins with RESULT. Exit code 1 if a value is missing, if two enclosures do not overlap, or if an error bound is larger than before.
import sys
from fractions import Fraction as F
def read(fn):
    v={}; r=[]
    for l in open(fn):
        w=l.split()
        if l.startswith('VALUE'): v[F(w[1])]=tuple(map(float,w[2:6]))
        elif l.startswith('RESULT'): r.append(l.strip())
    return v,r
old,_=read(sys.argv[1]); new={}; bad=[]
for fn in sys.argv[3:]:
    v,r=read(fn); new.update(v)
    if len(r)!=1 or not r[0].endswith('F > 0 certified at all'): bad.append('no certificate in '+fn)
want=None if sys.argv[2]=='any' else {F(x) for x in open(sys.argv[2]).read().split()}
if not new: bad.append('no values')
if want is not None and want!=set(new): bad.append('%d labels missing, %d not expected'%(len(want-set(new)),len(set(new)-want)))
worst=0.
for p,(g,e,h,k) in new.items():
    if p not in old: bad.append('label %s is not in the stored file'%p); continue
    G,E,H,K=old[p]; worst=max(worst,abs(g-G)/e,abs(h-H)/k)
    if not (abs(g-G)<=e+E and abs(h-H)<=k+K and e<=1.01*E and k<=1.01*K and g-e>0): bad.append('label %s differs'%p)
for b in bad[:20]: print(b)
print('RESULT %d values computed again: %s; largest difference divided by the error bound %.1e'%(len(new),'NOT in agreement' if bad else 'all F > 0, all in agreement with the stored values',worst)); sys.exit(1 if bad else 0)
