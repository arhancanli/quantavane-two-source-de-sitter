"""Control: do the starting cells of run.py contain every point of the corner |k| <= 0.01?  Pure Python, random letter values, logarithmic into every corner.
Letters j = 1/l, S = the sum of all small letters (Sigma of the README).  In the second blow-up (H2) the letter restricted by JR is j/h, NOT j: a cell list that forgets this was used once and left three gaps."""
import random,math
def point(r,sg):
    U=r.random; L=lambda a,b:10**r.uniform(a,b); P=lambda *f:r.choice(f)()
    j=P(U,lambda:L(-7,0),lambda:1-L(-9,-.3),lambda:r.uniform(.05,.45)); l=1/j; sl=P(lambda:L(-12,0),lambda:L(0,12),lambda:L(-1,1),lambda:L(-3,3)); Z=P(lambda:L(-12,0),lambda:L(0,12),lambda:L(-1,1),lambda:L(-3,3))   # s/l, and P l or P s
    e=P(lambda:L(-14,0),lambda:L(-3,0),lambda:L(-2.2,-1)); w=lambda:e*P(U,lambda:L(-8,0),lambda:0.); q=lambda:math.sqrt(e)*P(U,lambda:L(-8,0),lambda:0.)*r.choice((-1,1))
    M=min(w(),.01*l); al,be,ga=q(),q(),abs(q())
    if U()<.3: al=-be*l*l*(1+L(-8,-1)*r.choice((-1,1)))                                  # b much larger than j al
    if abs(al)>1: al=q()
    pt=dict(j=j,sl=sl,Z=Z,k=M*j,M=M,al=al,be=be,ga=ga); first=2*M+w()+w()+al*al+ga*ga+w()+w()+w()+q()**2+w()   # the part that is not in the second blow-up: |k|, Lambda, T, q22, g11, g12, p12, 1-d
    second=be*be+w()+w()+w()+q()**2+w()+w()                                              # q11, qb, g22, p21, 1-c, (s/l)(1-U)
    pt['S']=first+second; pt['R']=second; pt['b']=math.hypot((j*j*al-be)/2,j*j*ga); return pt
def inside(c,p):
    _,cmd,k0,k1,_m,ev=c; prog,sc,zc=cmd[0],cmd[2],cmd[3]; j,sl,Z,S=p['j'],p['sl'],p['Z'],p['S']
    if (sl<=1)!=(sc=='1') or (Z<=1)!=(zc=='1'): return False
    a,b=map(float,ev.get('JR','0:1').split(':')); eps=1e-9
    if prog.endswith('scal'):
        if not(k0<=p['k']<=k1 and a<=j<=b): return False
        return 'CUT' not in ev or S>=float(ev['CUT'])**2*(1-1e-12)
    ps=ev.get('PS'); iz=1/Z
    if 'H2' in ev:
        t2=S; S2=j*j+iz+p['R']/S; h2=S2+(sl/S if ps=='1' else 0); h=math.sqrt(h2)
        if h>float(ev['H0']) or not a<=j/h<=b: return False
        if ps=='1' and sl/(S*h2)>.5+eps: return False
        if ps=='2' and S*h2>sl: return False
    else:
        t2=S+(sl if ps=='1' else 0)
        if not a<=j<=b: return False
        if ps=='1' and sl/t2>.5+eps: return False
        if ps=='2' and S>sl: return False
        if 'CUT' in ev and j*j+iz+p['R']/t2<float(ev['CUT'])**2*(1-1e-12): return False
        if 'BM' in ev and (j<.5 or (p['b']<t2 if ev['BM']=='1' else p['b']>t2)): return False
    return k0<=math.sqrt(t2)<=k1
def uncovered(cells,n=30000,seed=1,sg=1):
    r=random.Random(seed); bad=0; used=[0]*len(cells); ex=None
    for _ in range(n):
        p=point(r,sg)
        if p['k']>.01 or p['S']<=0: continue
        hit=[i for i,c in enumerate(cells) if inside(c,p)]
        for i in hit: used[i]+=1
        if not hit: bad+=1; ex=p
    return bad,used,ex
