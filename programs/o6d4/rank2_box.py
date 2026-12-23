"""Theorem 25, the interval search.  python3 rank2_box.py first|second ++|+-|-+  [indices of pieces]
Signs of k and g; the range of e=1-h is cut into pieces.  EMPTY: every box was discarded, none unresolved, none open.  The start boxes and the range of e are compared with Lemmas 28 to 30 (rank2_bounds.py)."""
import os,re,subprocess,sys; HERE=os.path.dirname(os.path.abspath(__file__)); B=HERE+'/build'; sys.path.insert(0,HERE); from rank2_bounds import box,mixed
EMIN={'++':5e-7,'+-':1.2e-9,'-+':1e-7}; LETTERS=['k','g','p','n2','n3','e','R','S','t','y','o']
def build(prog):
    os.makedirs(B,exist_ok=True); src=prog.split('_flawed')[0]; exe=B+'/rank2_'+prog; subprocess.run([os.environ.get('CXX','clang++'),'-O2','-std=c++17','-ffp-contract=off','-fno-fast-math']+['-DFLAWED']*('flawed' in prog)+['-o',exe,HERE+'/rank2_%s.cpp'%src],check=True); return exe
def pieces(prog,s):
    """(lower e, upper e, bounds of p, n2, n3, |R| and |S|)"""
    if prog=='second':
        big={60:(60,104,104,327),100:(100,171,171,544),150:(150,255,255,815)}; q=[('0.5','1',big[60]),('0.2','0.5',big[60]),('0.05','0.2',big[100]),('0.01','0.05',big[150])]; small=(4,13,13,88); low=['1e-3','1e-5','1e-7']+['1e-8','1e-9']*(s!='-+')
    else:
        b={'++':(60,89,104,327),'+-':(60,63,2.5,196),'-+':(60,2.6,63,196)}[s]; w=(300,723,723,4850); q=[('0.5','1',w if s=='-+' else b),('0.35','0.5',b),('0.2','0.35',b),('0.05','0.2',w),('0.01','0.05',w)]; small=(4,13,13,88); low=['1e-3','1e-5','1e-7','1e-8','1e-9'] if s!='-+' else ['1e-3','1e-5']
    hi='0.01'
    for e in low: q.append((e,hi,small)); hi=e
    if prog=='first' and s=='-+': q+=[('1e-6','1e-5',(2.8,2.6,5.3,16)),('1e-7','1e-6',(2.8,2.6,5.3,16))]
    return q
def contains(q,s):
    lo,_,(P,N2,N3,RS)=q; lo=float(lo); P0=60 if lo>=.2 else 100 if lo>=.05 else 150 if lo>=.01 else 2.8; n2,n3,r=box(P0)
    if s!='++': big,sm,r=mixed(P0); n2,n3=(big,sm) if s=='+-' else (2.52,P0+2.45)
    return P>=P0 and N2>=n2 and N3>=n3 and RS>=r
def args(prog,s,e0,e1,b):
    P,N2,N3,RS=b; I=[(0,1),(0,1.1),(0,P),(0,N2),(0,N3),(e0,e1),(-RS,RS),(-RS,RS),(1,6),(0,.667),(0,1)]
    if prog=='first': return [str(x) for q in I for x in q]
    return ['%s=%s,%s'%((n,)+q) for n,q in zip(['k','g','p','m','n','e','R','S','t','y','o'],I)]+['x1=-1,1','x2=0,2']
SG={'+':'1','-':'-1'}
if __name__=='__main__':
    prog,s=sys.argv[1:3]; only=[int(i) for i in sys.argv[3:]]; exe=build(prog); pcs=pieces(prog,s); sg=[SG[c] for c in s]; empty=tot=0; lim=os.environ.get('SECONDS_PER_PIECE','3000')
    cover=float(pcs[0][1])==1 and all(float(a[0])==float(b[1]) for a,b in zip(pcs,pcs[1:])) and float(pcs[-1][0])<=EMIN[s]; inside=all(contains(q,s) for q in pcs)
    for i,(lo,hi,b) in enumerate(pcs):
        if only and i not in only: continue
        a=args(prog,s,lo,hi,b); cmd=[exe,lim,'1e-10']+a+sg if prog=='first' else [exe,HERE+'/rank2.eq']+sg+[lim,'1e-7']+a
        o=subprocess.run(cmd,capture_output=True,text=True).stdout.strip().split('\n')[-1]; z=re.match(r'boxes (\d+) unresolved (\d+) open (\d+) time \S+ s -> (.*)',o); good=z is not None and z[2]==z[3]=='0' and z[4]=='EMPTY'; empty+=good; tot+=int(z[1]) if z else 0; print('piece %2d  e in [%s,%s]  p<%g n2<%g n3<%g |R|,|S|<%g  %s'%((i,lo,hi)+b+(o,)),flush=True)
    print('RESULT program %d, signs %s: pieces EMPTY %d of %d | pieces cover the range of e: %s | start boxes contain the bounds of the lemmas: %s | boxes %d'%({'first':1,'second':2}[prog],s,empty,len(pcs),cover,inside,tot))
