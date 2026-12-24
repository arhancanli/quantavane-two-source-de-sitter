"""Control for the start boxes: DIRECTED search, not random sampling.  For every letter with a finite start bound a group of points climbs towards the largest and the smallest value of this letter, inside the set of points that satisfy only
the inequalities used in the hand proof of the box.  A bound that is too small is then exceeded.  The box is printed by the program itself (nil S, scal S); the letters are typed here from their definitions, not read from the program.
python3 startbox.py            all charts, both signs (about 40 s), and planted errors, which must be seen."""
import sys,re,time,os,subprocess; import numpy as np
INF=float('inf'); HERE=os.path.dirname(os.path.abspath(__file__))
CH={'out':{},'LB':{'LB':'1','KMAX':'0.01'},'t':{},'b1':{'BM':'1'},'b2':{'BM':'2'},'H':{'H2':'1','H0':'0.3'},'p1':{'PS':'1'},'p1H':{'PS':'1','H2':'1','H0':'0.4245'},'p2b1':{'PS':'2','BM':'1'},'p2b2':{'PS':'2','BM':'2'},'p2b1H1':{'PS':'2','BM':'1','H2':'1','H0':'0.4245','QH':'1'},'p2b1H2':{'PS':'2','BM':'1','H2':'1','H0':'0.4245','QH':'2'},'p2b2H':{'PS':'2','BM':'2','H2':'1','H0':'0.4245'}}
for _c in ('H','p2b1H1','p2b1H2','p2b2H'): CH[_c+'X']=dict(CH[_c],BIG='1',H0='0.15')      # X: large Sigma
KM=.01      # |k| in the outer cells of this part
def box(chart,sg,sc):
    if chart=='out': c=['./scal','S',str(sg),str(sc),repr(KM)]
    else: c=['./nil','S',str(sg),{'LB':'0.3'}.get(chart,'3.3' if 'X' in chart else '0.4243' if 'p' in chart else '0.3')]
    o=subprocess.run(c,cwd=HERE,capture_output=True,text=True,env=dict(os.environ,**CH[chart])).stdout; return {m[1]:(float(m[2]),float(m[3])) for m in re.finditer(r'START (\S+) (\S+) (\S+)',o)}
def model(z,chart,sg):
    """z = (|k|,j,s/l,P l,U,l a11,a22/l,l a2,c,d,p12,p21,kappa).  Lambda from (A); T from (a)+(b) (outer cells, LB) or from (C) (Sigma small); e from (r)."""
    ak,j,sl,Pl,U,al,be,ga,c,d,p,q,ka=z; k=sg*ak; l=1/j; s=sl*l; P=Pl*j; a11=al*j; a22=be*l; a2=ga*j; S,D=(l+j)/2,(l-j)/2; a0,a1=(a11+a22)/2,(a11-a22)/2; x=(al+be)/2; y=(al-be)/2; f=l*c+j*d; R=P*k*(f-s*U); e=1-k*R-(c+d)/2; Q=ka*ka; ps=P/s; big=chart in('out','LB')
    g=(k*k*s+R*R/P+4*k*x+2*k*k*S-2*k)/2
    if sg>0 and (chart=='LB' or 'p' in chart): g=np.maximum(g,0)      # k > 0, s <= l: (A) is not used (Lambda = 0 is put where (A) would give Lambda < 0): a LARGER set of points; no bound of these charts rests on (A)
    h1=(s*U-l*c+j*d)*a11-2*j*p*a2; h2=(s*U+l*c-j*d)*a22-2*l*q*a2; h3=s*U*a2-j*p*a22-l*q*a11
    q11,qb,q22=Q*a11**2,Q*a2**2,Q*a22**2; g11,g12,g22=l*l*ps*h1**2,l*l*ps*h3**2,j*j*ps*h2**2; W=l*(q11+qb)+j*(qb+q22); N=2/s*(y*y+a1*a1+2*a2*a2)
    if big: T=(2+2*k*k-(l-j)*4*(k+x/s)*y-(al**2+be**2+ga**2+j**4*ga**2+q11+q22+2*qb+g11+g12+g22+j**4*g12+c*c+d*d+p*p+q*q))/(2*S)-2*k-4*g
    else: T=2*k-4*a0-2*g-W-(s*(1-U)**2+l*((1-c)**2+q*q)+j*((1-d)**2+p*p))-e*e/P
    B=np.hypot(a1,a2)*j; su=sl*(1-U); Sg=2*ak*l+4*l*g+l*T+al**2+be**2+ga**2+q11+q22+qb+g11+g12+g22+p*p+q*q+abs(1-c)+abs(1-d)+abs(su); Zc=Pl*np.maximum(sl,1); sc1=sl<=1
    ok=(g>=0)&(T>=0)&(e>=0)&(e<=2)&(R*R<=e*(2-e))&(s*(1+k*k-U*U)>=2*N)&(ak*S<=(.4 if sg<0 else np.minimum(.4+ak,(2+ak)/3)))&(j<=1)&(j>0)&(ka>=0)&(ak>=0)&(sl>0)&(Pl>0)
    L={'j':j,'M':ak*l,'x':x,'y':y,'alpha':al,'beta':be,'gamma':ga,'U':U,'U.':U,'c':c,'d':d,'p12':p,'p21':q,'g^':l*g,'T^':l*T,'e':e,'2-e':2-e,'R':R,'su':su,'q11':q11,'qb':qb,'q22':q22,'g11':g11,'g12':g12,'g22':g22,'nu':ak*np.sqrt(s*l),'mu':k*k*s*l,'v2':l*R*R/P,'a1/s':a1/s,'a2/s':a2/s,'y/s':y/s,'s/l':sl,'j.al':j*a0,'j.a1':j*a1,'jj.gamma':j*a2,'j.b':B,'_sc1':sc1,'_Zc':1/Zc}
    if chart=='out': return ok&(ak<=KM),L
    if chart=='LB':
        r2=j*j+1/Pl+U*U+c*c+q*q+abs(1+be)+abs(1-sl)+q11+qb+g22; r=np.sqrt(r2); L.update({'j':j/r,'U':U/r,'c':c/r,'p21':q/r,'beta':(1+be)/r2,'s/l':(1-sl)/r2,'q11':q11/r2,'qb':qb/r2,'g22':g22/r2,'t':r,'Zc':1/Pl/r2}); L['_sc1']=sl>0; return ok&(r2<=.09)&(ak<=KM),L
    PS=int('p1' in chart)+2*int('p2' in chart); HM='H' in chart; BM=1 if 'b1' in chart else 2 if 'b2' in chart else 0; T1=.4243 if PS else .3; H0=.4245 if PS else .3; BG='X' in chart; T1,H0=(3.3,.15) if BG else (T1,H0); R2=be**2+q11+qb+g22+q*q+abs(1-c)+abs(su); t2=Sg+(sl if PS==1 and not HM else 0); ok=ok&(t2<=T1**2)&(Sg>0); h2=1.
    if HM: h2=j*j+1/Zc+(R2+(sl if PS==1 else 0))/Sg; ok=ok&(h2<=H0**2)&(Zc>=1)
    T2=t2*h2; ok=ok&(sc1 if PS else sl>=1)
    if BG and PS: ok=ok&(sl>=.25)
    if PS==1: ok=ok&(sl<=.5*T2)
    if PS==2: ok=ok&(sl>=T2)
    if BM: ok=ok&((B>=T2) if BM==1 else (B<=T2))
    if BM and not PS: ok=ok&(j>=.5)
    ok=ok&(4*abs(j*a1)*abs(1+a0/s)<=k*k+abs(1-c*c)+j*j*(2*ak*l+l*(4*g+T))+a11**2+(j*a2)**2+qb+j*j*(q22+g11+j*j*g12+p*p))      # from (c)
    if chart=='t': ok=ok&(j<=.5)
    t=np.sqrt(t2); h=np.sqrt(h2); Tt=t*h; pi=np.sqrt(sl) if PS==2 else 1.
    for n in ('c','d'): L[n]=1-L[n]
    for n,o in (('M',t2),('g^',t2),('T^',t2),('d',t2),('q22',t2),('g11',t2),('g12',t2),('e',t2),('c',T2),('su',T2),('beta',T2),('j.al',T2),('j.a1',T2),('q11',T2),('qb',T2),('g22',T2),('alpha',t),('gamma',t),('x',t),('y',t),('p12',t),('R',t),('nu',t),('p21',Tt),('j',h),('jj.gamma',T2 if BM==2 else Tt)): L[n]=L[n]/o
    if PS==1: L['s/l']=sl/T2
    if PS==2: L['y/s']=L['y/s']/(Tt/pi); L['a1/s']=L['a1/s']/(Tt/pi); L['kp']=Tt/pi; L['sqrt(s/l)']=pi
    beta=B/(Tt*pi); qq=T2/np.maximum(B,1e-300)
    if BM==1: L['j.b']=B/B; L['beta_']=beta; L['q_']=qq/h if 'p2b1H1' in chart else qq; 
    else: L['j.b']=B/T2
    L['h']=h/qq if 'p2b1H2' in chart else h; L['t']=t; L['Zc']=L['_Zc']/h2 if HM else np.minimum(Zc,1/Zc)
    if 'p2b1H1' in chart: ok=ok&(qq<=h)
    if 'p2b1H2' in chart: ok=ok&(qq>=h)
    return ok,L
def begin(chart,sg,rng,n=60000):
    u=lambda a,b:rng.uniform(a,b,n); lg=lambda a,b:10**rng.uniform(a,b,n); sn=lambda:rng.choice((-1,1),n); r=lambda:rng.random(n)*lg(-2,0)
    if chart=='out':
        j=np.where(rng.random(n)<.5,u(.05,1),lg(-3,0)); K=np.where(rng.random(n)<.5,u(0,.4),lg(-4,-.4)); return np.array([np.minimum(K*2*j/(1+j*j),KM*rng.random(n)),j,lg(-2,2),lg(-2,2),u(-1,1),u(-2,2),u(-2,2),u(0,2),u(-1.2,1.2),u(-1.2,1.2),u(-1,1),u(-1,1),lg(-2,1)])
    if chart=='LB':
        rho=.25*rng.random(n); j=rho*r(); return np.array([np.minimum(.8*rng.random(n)*j,.01),j,1+rho**2*r()*sn(),1/(rho**2*r()),rho*r()*sn(),u(-1.2,1.2),-1+rho**2*r()*sn(),u(0,1.2)*r(),rho*r()*sn(),u(-1.4,1.4),rho*r()*sn(),rho*r()*sn(),rho*lg(-2,.5)])
    PS=int('p1' in chart)+2*int('p2' in chart); HM='H' in chart; BM=1 if 'b1' in chart else 2 if 'b2' in chart else 0; e2=lg(-1.3,.9) if 'X' in chart and BM!=1 else lg(-7,-1.2); rt=np.sqrt(e2); h2=lg(-3,-1.7 if 'X' in chart else -1.3) if HM else 1.; T2=e2*h2
    j=np.sqrt(h2)*rng.random(n)*.8 if HM else u(.5,1) if BM and not PS else u(.02,.5) if chart=='t' else np.where(rng.random(n)<.7,u(.05,1),lg(-3,-.7)); sl=T2*r()*.3 if PS==1 else (u(.25,1) if 'X' in chart else np.minimum(1,T2*lg(0,5))) if PS==2 else np.where(rng.random(n)<.5,1+r(),lg(0,3)); Zc=1/(h2*r()*.5) if HM else lg(-1,3)
    ja=-T2*rng.random(n)*.2; a1=T2*r()*.5*sn(); lim=np.sqrt(T2*np.minimum(sl,1))*.3; gJ=np.minimum(T2*lg(0,2),lim) if BM==1 else T2*r()*.6 if BM==2 else np.minimum(np.sqrt(T2)*r(),lim)
    if PS==1: a1=np.minimum(abs(a1),.2*sl)*sn(); ja=-np.minimum(-ja,.3*sl); gJ=np.minimum(gJ,.2*sl)
    return np.array([e2*j*r()*.3*(1 if sg<0 else .05),j,sl,Zc/np.maximum(sl,1),1-T2*r()*.2/sl if PS!=1 or rng.random()<.5 else u(-.9,.99),(ja+a1)/j**2,ja-a1,gJ/j**2,1-T2*r()*.2,1-e2*r()*.2,rt*r()*.2*sn(),np.sqrt(T2)*r()*.2*sn(),lg(-2,0)])
def lift(z,chart,sg,rng):
    """k > 0: Lambda >= 0 in (A) needs k (s+P(f-sU)^2+2 sg) >= 2-4x, so |k| is put just above this value"""
    if sg<0 or chart=='LB' or 'p' in chart: return z
    n=z.shape[1]; big=10**rng.uniform(0,6,n); w=rng.random(n)<.5
    if chart!='LB' and 'p' not in chart: z[2]=np.where(w&(z[2]>=1),z[2]*big,z[2])
    z[3]=np.where(~w|(z[2]<1),z[3]*big,z[3]); j,sl,Pl,U,al,be=z[1:7]; l=1/j; s=sl*l; f=l*z[8]+j*z[9]; z[0]=(2-2*(al+be))/(s+Pl*j*(f-s*U)**2+l+j)*(1+10**rng.uniform(-6,-1,n)); return z
def climb(chart,sg,plant=None,sec=1.1):
    rng=np.random.default_rng(1); np.seterr(all='ignore'); z=lift(begin(chart,sg,rng),chart,sg,rng); ok,_=model(z,chart,sg); z=z[:,ok]; n0=z.shape[1]
    if n0<10: return 'only %d starting points'%n0,1
    Bx={sc:box(chart,sg,sc) for sc in ((1,2) if chart=='out' else (1,) if 'p' in chart or chart=='LB' else (2,))}
    for b in Bx.values():
        if not b: return 'no box printed',1
        for n,v in (plant or {}).items(): b[n]=(-v if b[n][0]<0 else b[n][0],v)
    L0=model(z[:,:1],chart,sg)[1]; obj=[(sc,m,d) for sc,b in Bx.items() for m,(lo,hi) in b.items() if m in L0 for d,v in ((1,hi),(-1,lo)) if abs(v)<INF and not(m in('j',) or v==0 and m not in('x','y'))]; w=24; m_=len(obj)*w; idx=np.repeat(np.arange(len(obj)),w); names=sorted({m for _,m,_ in obj}); col=np.array([names.index(obj[i][1]) for i in idx]); dirn=np.array([obj[i][2] for i in idx]); want=np.array([obj[i][0]==1 for i in idx])
    val=lambda L:np.array([np.broadcast_to(L[a],m_) for a in names])[col,np.arange(m_)]*dirn
    _,LA=model(z,chart,sg); sel=np.zeros(m_,int); have=np.ones(m_,bool)
    for i,(sc,m,d) in enumerate(obj):
        c=np.nonzero(LA['_sc1']==(sc==1))[0]
        if len(c)==0: have[idx==i]=False; continue
        v=np.broadcast_to(LA[m],z.shape[1])[c]*d; sel[idx==i]=np.resize(c[np.argsort(-v)[:w]],w)
    z=z[:,sel]; cur=val(model(z,chart,sg)[1]); end=time.time()+sec; out=chart in('out','LB')
    while time.time()<end:
        st=10**rng.uniform(-4,-.2,m_); mask=rng.random(z.shape)<rng.choice((.12,.3,1.)); y=z*(1+mask*st*rng.normal(size=z.shape)); q=rng.random(m_)<.2; y[4:12]+=np.where(q,1,0)*mask[4:12]*st*rng.normal(size=(8,m_))*(1 if out else .01)
        for i in (2,4,8,9): y[i]=np.where(rng.random(m_)<.25,1-(1-z[i])*(1+st*rng.normal(size=m_)),y[i])
        y[6]=np.where((rng.random(m_)<.3)&(chart=='LB'),-1+(1+z[6])*(1+st*rng.normal(size=m_)),y[6]); f=rng.random(m_)<.3; y[5]=np.where(f&(not out),-z[6]/z[1]**2*(1+(1+z[5]*z[1]**2/z[6])*(1+st*rng.normal(size=m_))),y[5])      # keeps j al fixed
        y[7]=abs(y[7]); y[1]=np.minimum(y[1],1); o,L=model(y,chart,sg); v=val(L); up=o&(L['_sc1']==want)&(v>=cur); z=np.where(up,y,z); cur=np.where(up,v,cur)
    bad=[]; worst=(0,'')
    for i,(sc,m,d) in enumerate(obj):
        if not have[idx==i].any(): continue
        b=Bx[sc][m][1 if d>0 else 0]*d; x=cur[idx==i].max(); r=x/b if b>0 else 0; worst=max(worst,(r,m)) if r<1-1e-9 or m not in('t','j.b','kp','q_','h','sqrt(s/l)','s/l') else worst
        if x>b+1e-9*max(1,abs(b)): bad.append('%s%s found %.4g bound %.4g'%(m,'+' if d>0 else '-',x*d,b*d))
    return 'points %d, bounds %d, largest/bound %.3f (%s) %s'%(n0,len(obj),worst[0],worst[1],'; '.join(bad)[:500]),len(bad)
def everything(D):
    for chart,sg,plant in (('out',-1,{'c':1.3}),('out',-1,{'M':.6}),('LB',-1,{'d':1.2}),('b1',-1,{'T^':.5}),('p2b2',-1,{'j.al':.08}),('p1',-1,{'y/s':.3}),('p2b1H1',-1,{'beta_':.2})):
        t,b=climb(chart,sg,plant,.8); yield 'planted error %s in chart %s must be seen: %s'%(plant,chart,t),not any(' %s%s found'%(n,q) in ' ; '+t.replace('  ',' ') or '%s%s found'%(n,q) in t for n in plant for q in '+-')
    for sg in (-1,1):
        for chart in CH: t,b=climb(chart,sg); yield 'chart %s sign %+d: %s'%(chart,sg,t),b
if __name__=='__main__':
    n=0
    for nm,bad in everything(HERE): print('FAILED' if bad else 'ok',nm,flush=True); n+=bool(bad)
    sys.exit(1 if n else 0)
