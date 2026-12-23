#!/usr/bin/env python3
"""Exact check of the positive results (Theorems 4, 5, 6(a)). It only adds up the rows listed in certificates.json. Fractions, standard library only.
Theorem 1(b) of the paper: an inequality  sum a_l S(I_l) >= sum c_r S(J_r)  passes to the boundary if for every choice x in {0,1}^N
    sum a_l S(I_l + x_l b) - sum [(c_r - z_r) S(J_r) + z_r S(J_r + b)]   with some 0 <= z_r <= c_r
is a sum with positive weights of (i) instances of the inequality for disjoint groups of the regions b,A,B,..., with O never in a
group, and (ii) conditional mutual informations. The program adds these rows, checks the identity term by term, and checks that the
choices x together with their images under the symmetries of the inequality are all 2^N choices."""
import json,itertools,sys
from fractions import Fraction as F
bad=0
def check(ok,text):
    global bad
    if not ok: bad+=1
    print(('ok      ' if ok else 'FAILED  ')+text)
def certificate(L,c):
    """None if the certificate c proves the choice c['x'] of the law L, otherwise the reason"""
    P=L['parties']; law=L['law']; atoms=frozenset('b'+P+'O'); d={}
    def add(s,w):
        s=frozenset(s); s=atoms-s if 'O' in s else s       # purity: S(X) = S(complement)
        if s: d[s]=d.get(s,0)+w
    for w,txt in c['instances']:
        g=[z.replace('-','') for z in txt.split('|')]; used=''.join(g); w=F(w)
        if w<=0 or len(g)!=len(P) or len(set(used))!=len(used) or not set(used)<=atoms-{'O'}: return 'not an instance: '+txt
        for s,v in law.items(): add(''.join(g[P.index(z)] for z in s),w*v)
    for w,txt in c['ssa']:
        xy,z=txt.split('|'); x,y=xy.split(':'); z=z.replace('-',''); w=F(w); used=x+y+z
        if w<=0 or not x or not y or len(set(used))!=len(used) or not set(used)<=atoms: return 'not a conditional mutual information: '+txt
        for s,v in ((x+z,1),(y+z,1),(x+y+z,-1),(z,-1)): add(s,w*v)
    left=[s for s in law if law[s]>0]
    if len(c['x'])!=len(left): return 'wrong length of x'
    for s,e in zip(left,c['x']): add(s+('b' if e=='1' else ''),-law[s])
    for s,v in law.items():
        if v<0:
            z0=-d.pop(frozenset(s),0); z1=-d.pop(frozenset(s+'b'),0)
            if z0<0 or z1<0 or z0+z1!=-v: return 'term S(%s) is wrong'%s
    return 'terms are left over' if any(d.values()) else None
def images(L,x):
    P=L['parties']; law=L['law']; left=[frozenset(s) for s in law if law[s]>0]; out=set()
    for p in L['symmetries']:
        t=dict(zip(P+'O',p))
        if sorted(p)!=sorted(P+'O') or t['O']!='O' or {frozenset(t[z] for z in s):v for s,v in law.items()}!={frozenset(s):v for s,v in law.items()}: raise SystemExit('not a symmetry: '+p)
        y=[None]*len(left)
        for s,e in zip(left,x): y[left.index(frozenset(t[z] for z in s))]=e
        out.add(''.join(y))
    return out
data=json.load(open('certificates.json'))['laws']; facets=json.load(open('inequalities.json'))['facets']
for L in data:
    why=[certificate(L,c) for c in L['certificates']]; cover=set().union(*[images(L,c['x']) for c in L['certificates']]); l=sum(v>0 for v in L['law'].values())
    most=max(len(c['instances'])+len(c['ssa']) for c in L['certificates'])
    check(not any(why) and len(cover)==2**l,'%s: %d identities, at most %d terms each, cover %d of %d choices'%(L['name'],len(why),most,len(cover),2**l))
by={L['name']:L for L in data}
ing={'AB':1,'AC':1,'AD':1,'BC':1,'BD':1,'A':-1,'B':-1,'CD':-1,'ABC':-1,'ABD':-1}
check(by['Ingleton']['law']==ing and by['F1, five parties']['law']==facets['F1'],'the first two laws are Ingleton and F1')
def pure(f): return {(frozenset('ABCDEO')-frozenset(s) if 'O' in s else frozenset(s)):v for s,v in f.items()}
cyc=next(L['law'] for L in data if L['parties']=='ABCDE' and L['name']!='F1, five parties')
check(any(pure({''.join(p['ABCDEO'.index(z)] for z in s):v for s,v in cyc.items()})==pure(facets['F2']) for p in itertools.permutations('ABCDEO')),'the cyclic law for five parties is F2 after a relabelling')
print('--- controls: wrong certificates that have to be rejected')
L=by['Ingleton']; c=next(c for c in L['certificates'] if c['x']=='11111')
def broken(**k): d=json.loads(json.dumps(c)); d.update(k); return certificate(L,d) is not None
w=[['1/3',c['instances'][0][1]]]+c['instances'][1:]
check(broken(instances=w),'one weight changed'); check(broken(x='11110'),'one digit of x changed'); check(broken(ssa=c['ssa'][1:]),'one conditional mutual information left out')
check(broken(instances=[]),'strong subadditivity alone'); check(broken(ssa=[['-1',t] for w,t in c['ssa']]),'negative weights')
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d CHECKS FAILED'%bad); sys.exit(bad>0)
