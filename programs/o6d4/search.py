"""Rank one: the search with interval arithmetic.  python3 search.py first | second  [seconds per slice, default 900]
Compiles first.cpp or second.cpp (clang++, or the compiler in the variable CXX) into the folder build, cuts the three start regions into 17 slices and runs the program on each.  EMPTY means that every box was discarded:
no box unresolved, none open.  Regions, with V = n((x-z)^2+y^2) and Q3 as in the paper: S (Q3 <= 6, V <= 5), V (V >= 5), Q (Q3 >= 6, V <= 5).  S uses system_S.txt, V and Q use system_U.txt.
Program 2 reads the systems without the last 8 lines and derives these itself; here its result is compared with the files of program 1."""
import os,re,subprocess,sys,math; HERE=os.path.dirname(os.path.abspath(__file__)); B=HERE+'/build'
FLAGS={'first':['-ffp-contract=off','-fno-fast-math'],'second':['-frounding-math','-ffp-model=strict','-ffp-contract=off'],'first_flawed':['-ffp-contract=off','-fno-fast-math','-DFLAWED']}
def build(prog):
    os.makedirs(B,exist_ok=True); subprocess.run([os.environ.get('CXX','clang++'),'-O2','-std=c++17',*FLAGS[prog],'-o',B+'/'+prog,HERE+'/'+prog.split('_')[0]+'.cpp'],check=True); return B+'/'+prog
def region(r): return [l.split() for l in open(HERE+'/region_%s.txt'%r) if l.strip()]
def polys(text):
    L=text.split('\n'); nv,nc=map(int,L[0].split()); V=L[1].split(); i=2; o={}
    for _ in range(nc):
        nm,M=L[i].split(); i+=1; d={}
        for __ in range(int(M)): t=list(map(int,L[i].split())); i+=1; k=tuple(sorted(zip(t[2::2],t[3::2]))); d[k]=d.get(k,0)+t[0]
        o[nm]=d
    return V,o
if __name__=='__main__':
    prog=sys.argv[1]; limit=sys.argv[2] if len(sys.argv)>2 else '900'; exe=build(prog); same=True
    if prog=='second':
        for a,b in (('system_S.txt','system_S_91.txt'),('system_U.txt','system_U_86.txt')):
            V1,o1=polys(open(HERE+'/'+a).read()); V2,o2=polys(subprocess.run([exe,'-dump',HERE+'/'+b],capture_output=True,text=True).stdout); eq=V1==V2 and set(o1)==set(o2) and all(o1[q]==o2[q] or {k:-v for k,v in o1[q].items()}==o2[q] for q in o1); same&=eq; print('program 2 derives from',b,'the system of',a,':',eq)
    S,V,Q=({l[0]:(float(l[1]),float(l[2])) for l in region(r)} for r in 'SVQ'); inf=math.inf
    cover=S['V']==(0,5) and Q['V']==(0,5) and V['V']==(5,inf) and S['Q3']==(0,6) and Q['Q3']==(6,inf) and V['Q3']==(0,inf) and all(R['n']==(0,1) and R['T']==(0,8) for R in (S,V,Q)); print('the three regions cover V >= 0, Q3 >= 0, and each has 0 <= n <= 1, 0 <= T <= 8:',cover); empty=0; tot=0; jobs=[]
    for r in 'QVS':
        for i,(n0,n1) in enumerate([(0,1)] if r=='Q' else [(0,.25),(.25,.5),(.5,.75),(.75,1)]):
            for j,(t0,t1) in enumerate([(0,8)] if r=='Q' else [(0,4),(4,8)]): jobs.append((r,'%s_%d%d'%(r,i,j),n0,n1,t0,t1))
    only=os.environ.get('SLICES','').split()
    for r,name,n0,n1,t0,t1 in jobs:
        if only and name not in only: continue
        fn=B+'/'+name+'.txt'; open(fn,'w').write('\n'.join(' '.join([l[0],repr(n0),repr(n1),l[3]] if l[0]=='n' else [l[0],repr(t0),repr(t1),l[3]] if l[0]=='T' else l) for l in region(r))+'\n')
        sysf={'first':{'S':'system_S.txt','U':'system_U.txt'},'second':{'S':'system_S_91.txt','U':'system_U_86.txt'}}[prog]['S' if r=='S' else 'U']
        o=subprocess.run([exe,HERE+'/'+sysf,fn,limit],capture_output=True,text=True).stdout.strip().split('\n')[-1]; m=re.search(r'boxes (\d+) unresolved (\d+) open (\d+).*nan (\d+) time ([\d.]+) s -> (.*)',o); ok=m is not None and m.group(6)=='EMPTY' and m.group(2)==m.group(3)==m.group(4)=='0'; empty+=ok; tot+=int(m.group(1)) if m else 0
        print('%s  n in [%g,%g]  T in [%g,%g]  boxes %s unresolved %s open %s nan %s  %s s  %s'%((name,n0,n1,t0,t1)+(m.groups() if m else ('?',)*6)),flush=True)
    print('RESULT program %s: slices EMPTY %d of %d | regions cover: %s | derived lines agree: %s | boxes %d'%({'first':1,'second':2}[prog],empty,len(jobs),cover,same,tot))
