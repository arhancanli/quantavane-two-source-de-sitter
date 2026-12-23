"""Controls of the two search programs with known points (rank2_points.txt).  python3 rank2_controls.py [points per sign case, default 12]
The points do not solve the system of Lemma 26.  They solve it when constants are added to the five equations Z2, Q1, Q2, Q3, Z3 and to the sums that contain them.  The programs carry these constants through the same functions as in the search.
(a) the boxes that contain the point are followed from a large box to a small one: none may be discarded.  (b) the search itself in a box of +-2 per cent around the point: never EMPTY.
(c) the same search without the constants, so without a solution: EMPTY.  (d) program 1 with an earlier, false version of one cut (-DFLAWED): it must fail (a) and (b)."""
import os,re,subprocess,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); from rank2_box import build,B
NP=int(sys.argv[1]) if len(sys.argv)>1 else 12; EXE={q:build(q) for q in ('first','second','first_flawed')}; P=[l.split() for l in open(HERE+'/rank2_points.txt') if l[0]!='#']; run=lambda c: subprocess.run(c,capture_output=True,text=True).stdout.strip().split('\n')[-1]
NM=['k','g','p','m','n','e','R','S','t','y','o']; stat={q:[0,0,0,0,0] for q in EXE}; res=0.
for s in (['1','1'],['1','-1'],['-1','1']):
    pts=[l[2:] for l in P if l[:2]==s][:NP]
    for q in EXE:
        fn=B+'/rank2_follow.txt'; open(fn,'w').write('\n'.join(' '.join(l[:18] if q=='second' else l[:5]+[repr(1-float(l[5]))]+l[6:11]+l[18:23]) for l in pts)+'\n')
        o=run([EXE[q],HERE+'/rank2.eq']+s+['follow',fn] if q=='second' else [EXE[q],'follow',fn]+s); print(q,o); n,small,lost=map(int,re.search(r'points (\d+),? followed to width \S+: (\d+), lost:? (\d+)',o).groups()); res=max(res,float(o.split()[-1])); st=stat[q]; st[0]+=n; st[1]+=lost
        for l in pts:
            x=[float(z) for z in l[:18]]; I=[(z-.02*abs(z),z+.02*abs(z)) for z in x]; I[8]=(max(I[8][0],1.),I[8][1]); I[5]=(I[5][0],min(I[5][1],1.))
            for con in (True,False):
                lim='0.4' if con else '60'                               # with the constants there is a solution, so the search cannot end
                if q=='second': c=[EXE[q],HERE+'/rank2.eq']+s+[lim,'1e-6']+['%s=%r,%r'%((a,)+b) for a,b in zip(NM+['x1','x2'],I[:13])]+['point='+','.join(l[:18])]*con
                else: c=[EXE[q],lim,'1e-6']+[repr(z) for b in I[:11] for z in b]+s+(l[18:23] if con else [])
                e='-> EMPTY' in run(c); st[2 if con else 3]+=e
n=stat['first'][0]; f,g,w=stat['first'],stat['second'],stat['first_flawed']; print({q:dict(points=v[0],lost=v[1],empty_with_constants=v[2],empty_without=v[3]) for q,v in stat.items()})
print('RESULT %d points: (a) lost %d and %d of them | (b) said EMPTY %d and %d times | (c) EMPTY without the constants, both programs: %s | (d) the false cut loses all points and says EMPTY each time: %s'%(n,f[1],g[1],f[2],g[2],f[3]==n and g[3]==n,w[1]==n and w[2]==n))
