# same_path_2.py OLD NEW : NEW differs from OLD in exactly four places: (1) a second way of writing the two numbers f and F, used only for the shares in FS;
# (2) the list FS and one more control share; (3) in test(): the comparison of the two ways and the new control. Undoing them must give OLD byte for byte.
# So for every share that is not in FS the two programs take the same steps, and a CLOSED line of OLD holds for NEW.
import sys
A1="    if cho<2: g,sx=((1+3*h)/40,3*x/40)"
FORM="""    if sh in FS:                                                      # the same f and F, written without large terms that cancel (chart 3, par 1 only)
        k1=(1+q).inv(); F=4*L*k1*x2.inv()+x3*(w*iq-4*(K+aKK+L+Q2-Q2*x3)*k1)
        f=h*(om*Qe*(x3*p2)+h*(K*p2.sq()+(aKK*(x2*(3+2*x+x2))+L*(3+x*(6+x*(9+x*(12+x*(15+x*(10+5*x))))))*x2.inv())/3))*((1+q)/2+aK*x2).inv()
        if sh=='control_mid': J=J*Fr(2,5)                             # a false inequality
"""
A2="def bg(par,z):\n"
FSL="S['control_mid']=(1,3,2,(0.,39/256),((0.,2.**-20),(0.,1/256),(0.,1/16),(3/32,1/8))); FS=('c1_mid','control_mid')   # shares with the second form of f and F\n"
A3="    k6=1-2*Fr(24495,10**4)/5; "
TEST="""    z=[I(p+(q-p)*r.random(20000)) for p,q in S['c1_mid'][4]]; c,pm=poly('c1_mid',z); fs=FS; globals()['FS']=(); d,_=poly('c1_mid',z); globals()['FS']=fs; n=sum(int((~((u.a<=v.b)&(v.a<=u.b))).sum()) for u,v in zip(c,d))
    v=far2(Fr(1,4)); ok&=v>0; print('far2: r>=4 r_h: %.4f (covers the slow part 3/32<=x<=1/4 of c1_mid a second time)'%v)
    ok&=n==0; print('two forms of f and F: %d of 140000 coefficients do not meet (must be 0)'%n)
    z=S['control_mid'][4]; c,m,_=close('control_mid',np.array([[q[0]] for q in z]),np.array([[q[1]] for q in z]),time.time()+20,2e5); ok&=not c; print('control_mid must stay open:',not c)
    z=[I(p+(q-p)*r.random(20000)) for p,q in z]; c,pm=poly('control_mid',z); lo=I(0.); p=pm*I(r.random(20000))
    for q in reversed(c): lo=lo*p+q
    neg=int((lo.b<0).sum()); ok&=neg>0; print('control_mid: negative at %d of 20000 points (must be > 0)'%neg)
"""
def forward(s):
    for a,b in ((A1,FORM),(A2,FSL),(A3,TEST)):
        assert s.count(a)==1; s=s.replace(a,b+a)
    return s
if __name__=='__main__':
    o,n=open(sys.argv[1]).read(),open(sys.argv[2]).read()
    if sys.argv[3:]==['write']: open(sys.argv[2],'w').write(forward(o)); sys.exit(0)
    ok=forward(o)==n and "FS=('c1_mid','control_mid')" in n
    print('RESULT same steps for every other share' if ok else 'RESULT DIFFERENT'); sys.exit(not ok)
