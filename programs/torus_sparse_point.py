"""Section 4, 'A second member of the family': the sparse O4/D6 solution with 22 numbers and 22 equations, the one whose existence is proved in Lean (../lean/QGdSToMain.lean).
Frame: O4-planes along e4, D6-branes along e1 e2 e3.  Lam=1.  Brackets [e1,e5]=a1 e4, [e3,e5]=a2 e4, [e5,e6]=a3 e4, [e4,e5]=n1 e1+n2 e2;
H=h1 e125+h2 e135+h3 e136+h4 e236+h5 e256; F2=p1 e15+p2 e16+p3 e25+p4 e26+p5 e35+p6 e36; F4=g1 e1234+g2 e1245+g3 e1246+g4 e2346.
1. the 22 printed equations in plain arithmetic, with the five printed decimals and with twelve; 2. exact, over Q: they span the same space as all residuals of program A, of program B,
and as the 22 equations in the Lean file; 3. interval (Krawczyk) test: one zero within 2^-80; 4. residuals in torus_second_equations.py; 5. the algebra, invariants, and a negative direction of the potential."""
import re,sys,flint,numpy as np
from flint import fmpq_mpoly_ctx,Ordering,fmpq,fmpq_mat,arb,arb_mat,ctx
NUM='''a1=10.345868217540 a2=12.042393789813 a3=4.735915803820 n1=-6.849368077263 n2=-0.757400978188 h1=12.573873388457 h2=0.479923965713 h3=-0.487442157828 h4=4.408062375790 h5=0.517974626208
p1=-2.142218670050 p2=-4.217136325318 p3=-2.149950134314 p4=-0.647531877067 p5=-0.536094790046 p6=11.099191408733 g1=5.540505050469 g2=0.412104030337 g3=-10.293603659864 g4=-7.667931540595
t4=379.892006844994 t6=-29.375160201199'''
DEFS=[('HH','h1**2+h2**2+h3**2+h4**2+h5**2'),('PP','p1**2+p2**2+p3**2+p4**2+p5**2+p6**2'),('GG','g1**2+g2**2+g3**2+g4**2'),('AA','a1**2+a2**2+a3**2'),('NN','n1**2+n2**2'),('b','t4+t6-2')]
EQ=[('4 Lam','4','t4+t6-PP-GG'),('dilaton','3*PP+GG','2*HH+t4+3*t6'),('dF2 on 456','-t6','n1*p2+n2*p4'),('dF4-H F2 on 12356','t4','-a1*g4-a2*g3+a3*g1+h1*p6-h2*p4+h3*p3-h4*p1'),
 ('dH','n1*h3','-n2*h4'),('F2 equation','a1*p1+a2*p5','h1*g2+h4*g4'),('H equation e14','a2*h2','p3*g2+p4*g3'),('H equation e24','a1*h1','a3*h5+p1*g2+p2*g3-p6*g4'),('H equation e34','a1*h2','p4*g4'),
 ('Einstein 12','n1*n2','h3*h4+p1*p3+p2*p4'),('Einstein 13','a1*a2','g3*g4-p1*p5-p2*p6'),('Einstein 16','a1*a3','h1*h5-g1*g4'),('Einstein 23','h1*h2','-(p3*p5+p4*p6)'),('Einstein 35','h4*h5','g1*g2'),('Einstein 36','a2*a3','-g1*g3'),
 ('Einstein 56','h2*h3+g2*g3','-(p1*p2+p3*p4+p5*p6)'),('Einstein 11','n1**2-a1**2','h1**2+h2**2+h3**2+p1**2+p2**2+g1**2+g2**2+g3**2+t6-b'),('Einstein 22','n2**2','h1**2+h4**2+h5**2+p3**2+p4**2+GG+t6-b'),
 ('Einstein 33','-a2**2','h2**2+h3**2+h4**2+p5**2+p6**2+g1**2+g4**2+t6-b'),('Einstein 44','AA-NN','GG+t4-b'),('Einstein 55','-AA-NN-2*a1*n1','h1**2+h2**2+h5**2+p1**2+p3**2+p5**2+g2**2-b'),('Einstein 66','-a3**2','h3**2+h4**2+h5**2+p2**2+p4**2+p6**2+g3**2+g4**2-b')]
U=[x.split('=')[0] for x in NUM.split()]; n=len(U); val={x.split('=')[0]:x.split('=')[1] for x in NUM.split()}
def table(digits,show):
    v={u:round(float(val[u]),digits) for u in U}; w=0.
    for m,s in DEFS: v[m]=eval(s,{},v)
    for m,l,r in EQ:
        L,R=eval(l,{},v),eval(r,{},v); w=max(w,abs(L-R))
        if show: print('  %-20s %-20s = %-62s %12.5f %12.5f'%(m,l,r,L,R))
    return w
def rank(Ps):
    mons={}; rows=[[(mons.setdefault(tuple(int(a) for a in e),len(mons)),c) for e,c in p.terms()] for p in Ps]; A=fmpq_mat(len(Ps),len(mons))
    for i,r in enumerate(rows):
        for j,c in r: A[i,j]=c
    return A.rank()
def ev(p,X):
    s=arb(0)
    for e,c in p.terms():
        t=arb(c)
        for i,a in enumerate(e):
            for _ in range(int(a)): t=t*X[i]
        s=s+t
    return s
if __name__=='__main__':
    w12=table(12,True); w5=table(5,False); print('%d numbers, %d equations; largest difference of the two sides: %.1e with twelve decimals, %.1e with five'%(n,len(EQ),w12,w5))
    ctx.prec=300; Rg=fmpq_mpoly_ctx.get(U,Ordering.degrevlex); g=dict(zip(U,Rg.gens())); one=Rg.constant(1); v=dict(g)
    for m,s in DEFS: v[m]=eval(s,{},v)
    P=[one*eval(l,{},v)-one*eval(r,{},v) for _,l,r in EQ]; same=[]
    txt=open('../lean/QGdSToCfg.lean',encoding='utf8').read(); txt=txt[txt.index('structure Pt.Eqs'):txt.index('/-! Ordered components')]; txt=txt.split('where',1)[1]; sb=str.maketrans('₀₁₂₃₄₅₆','0123456'); LE=[]
    for blk in re.split(r'\n  (?=\w+ : )',txt):
        if ' : ' in blk:
            e=blk.split(' : ',1)[1].replace('\n',' ').translate(sb).replace('p.','').replace('^','**'); a,bb=e.split('='); LE.append(one*eval(a,{},g)-one*eval(bb,{},g))
    import classes; from classes import content
    def sub(G):
        S={'f_415':G['a1'],'f_435':G['a2'],'f_456':G['a3'],'f_145':G['n1'],'f_245':G['n2'],'H_125':G['h1'],'H_135':G['h2'],'H_136':G['h3'],'H_236':G['h4'],'H_256':G['h5'],'F2_15':G['p1'],'F2_16':G['p2'],'F2_25':G['p3'],'F2_26':G['p4'],'F2_35':G['p5'],'F2_36':G['p6'],
           'F4_1234':G['g1'],'F4_1245':G['g2'],'F4_1246':G['g3'],'F4_2346':G['g4'],'t0':G['t4'],'t1':G['t6'],'Lam':G['a1'].context().constant(1)}
        for a in content([(4,(4,))]): S.setdefault(a[0]+'_'+''.join(map(str,a[1])),0)
        return S
    r0=rank(P); rl=rank(LE); r=rank(P+LE); same.append(len(LE)==22 and r0==rl==r==22); print('equations read from the Lean file %d; ranks: printed %d, Lean %d, together %d'%(len(LE),r0,rl,r))
    for prog in 'AB':
        cx,nm,G,Q=classes.system([(4,(4,))],[(4,(4,)),(6,(1,2,3))],prog,sub=sub,extra=U); vv={u:G[u] for u in U}; c1=cx.constant(1)
        for m,s in DEFS: vv[m]=eval(s,{},vv)
        P2=[c1*eval(l,{},vv)-c1*eval(rr,{},vv) for _,l,rr in EQ]; q=[c1*x for x in Q.values()]; a=(rank(q),rank(P2),rank(q+P2)); same.append(a==(22,22,22)); print('program %s: non-zero residuals %d; ranks: residuals %d, printed %d, together %d'%((prog,len(q))+a))
    D=[[p.derivative(i) for i in range(n)] for p in P]; X=[arb(val[u]) for u in U]; JX=lambda X:arb_mat(n,n,[ev(d,X) for r in D for d in r]); mid=lambda M:arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()])
    for it in range(8): dx=mid(JX(X)).solve(arb_mat(n,1,[ev(p,X) for p in P])); X=[arb((X[i]-dx[i,0]).mid()) for i in range(n)]
    rad=arb(2)**-80; box=[x+arb(0,rad) for x in X]; Y=mid(mid(JX(X)).inv()); J=Y*JX(box); f0=Y*arb_mat(n,1,[ev(p,X) for p in P]); K=[-f0[i,0]+sum(((1 if i==j else 0)-J[i,j])*arb(0,rad) for j in range(n)) for i in range(n)]
    ok=all(abs(k)<rad for k in K) and bool(box[U.index('t4')]>0) and bool(box[U.index('t6')]<0); print('interval test: one zero within 2^-80 of the centre, t4>0>t6: %s; shift of the printed numbers %.1e'%(ok,max(abs(float((x-arb(val[u])).mid())) for x,u in zip(X,U))))
    from torus_second_equations import equations
    q=dict(zip(U,X)); f={(4,1,5):q['a1'],(4,3,5):q['a2'],(4,5,6):q['a3'],(1,4,5):q['n1'],(2,4,5):q['n2']}; H={(1,2,5):q['h1'],(1,3,5):q['h2'],(1,3,6):q['h3'],(2,3,6):q['h4'],(2,5,6):q['h5']}
    F={2:{(1,5):q['p1'],(1,6):q['p2'],(2,5):q['p3'],(2,6):q['p4'],(3,5):q['p5'],(3,6):q['p6']},4:{(1,2,3,4):q['g1'],(1,2,4,5):q['g2'],(1,2,4,6):q['g3'],(2,3,4,6):q['g4']}}
    E,R4,R6=equations(f,H,F,[((4,),q['t4']*5),((1,2,3),q['t6']*7)],'A'); sec=max(abs(float(e.mid())) for e in E.values()); print('torus_second_equations.py: %d components, largest residual %.1e, R4 %s, R6 %s'%(len(E),sec,R4.str(12,radius=False),R6.str(12,radius=False)))
    z={u:float(x) for u,x in q.items()}; ad=np.zeros((6,6)); ad[3,0]=z['a1']; ad[3,2]=z['a2']; ad[3,5]=-z['a3']; ad[0,3]=z['n1']; ad[1,3]=z['n2']; R5=np.delete(np.delete(ad,4,0),4,1); om2=-z['a1']*z['n1']; ker=5-np.linalg.matrix_rank(R5)
    alg=ker==3 and np.abs(R5@R5@R5+om2*R5).max()<1e-9 and om2>0; al=np.sqrt(z['a1']**2+z['a2']**2+z['a3']**2); C2=z['h3']**2+z['h4']**2; ka=z['t4']/np.sqrt(om2*C2)
    print('ad(e5) on <e1,e2,e3,e4,e6>: kernel of dimension %d, ad^3=-omega^2 ad with omega %.6f: %s (algebra e(2)+R^3)'%(ker,np.sqrt(om2),alg)); print('invariants: |C|^2/t4 %.4f (below 0.066: first surface), kappa %.4f, sine of the tilt %.4f'%(C2/z['t4'],ka,z['a3']/al))
    # potential under e^a -> exp(y_a) e^a and a shift d of the four-dimensional dilaton, as in the proof of Proposition 12; one row (c, coefficient of d, coefficients of y) for each exponential
    rows=[]; vec=lambda **k: np.array([k.get('y%d'%i,0) for i in range(1,7)],float)
    for (a,b_,c_),x in f.items(): y=np.zeros(6); y[a-1]+=2; y[b_-1]-=2; y[c_-1]-=2; rows.append((.25*float(x)**2,2,y))
    rows.append((.5*z['a1']*z['n1'],2,vec(y5=-2)))
    for k,x in H.items(): y=np.zeros(6); y[[i-1 for i in k]]-=2; rows.append((.25*float(x)**2,2,y))
    for fq in F.values():
        for k,x in fq.items(): y=np.ones(6); y[[i-1 for i in k]]-=2; rows.append((.25*float(x)**2,4,y))
    for k,t in (((4,),z['t4']),((1,2,3),z['t6'])): y=-.5*np.ones(6); y[[i-1 for i in k]]+=1; rows.append((-.5*t,3,y))
    cf=np.array([r_[0] for r_ in rows]); L=np.array([np.r_[r_[1],r_[2]] for r_ in rows]); V=cf.sum(); gr=np.abs(cf@L).max(); Kin=np.diag([2.]+[1.]*6)**.5; Hs=np.linalg.inv(Kin)@(L.T@(cf[:,None]*L))@np.linalg.inv(Kin); lo=np.linalg.eigvalsh(Hs)[0]
    print('potential: V %.9f, gradient %.0e, smallest second derivative in these seven directions %.4f V'%(V,gr,lo))
    cnt=sum(len(list(p.terms())) for p in P)
    import torus_hand_check as TH; UU=[a.split('=')[0] for a in TH.NUM.split()]; R2=fmpq_mpoly_ctx.get(UU,Ordering.degrevlex); g2=dict(zip(UU,R2.gens())); o2=R2.constant(1); v2=dict(g2)
    for m,s in TH.DEFS: v2[m]=eval(s,{},v2)
    P3=[o2*eval(l,{},v2)-o2*eval(rr,{},v2) for _,l,rr in TH.EQ]; print('monomials in all equations: %d here (degree at most %d), %d in the 24 equations of the first point (degree up to %d)'%(cnt,max(p.total_degree() for p in P),sum(len(list(p.terms())) for p in P3),max(p.total_degree() for p in P3)))
    print('RESULT equations %d unknowns %d, sides agree to 1e-9: %s | same span as programs A, B and the Lean file: %s | certified zero, t4>0>t6: %s | second program below 1e-60: %s | algebra: %s | tachyon: %s | all: %s'%(len(EQ),n,w12<1e-9,all(same),ok,sec<1e-60,bool(alg),bool(lo<-1),w12<1e-9 and all(same) and ok and sec<1e-60 and bool(alg) and bool(lo<-1)))
