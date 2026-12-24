# usage: python3 coverage.py NMIN files... : reads the lines ROOT and RESULT of all shares and checks with exact fractions that the closed root boxes tile the whole parameter range of each chart.
import sys
from fractions import Fraction as Fr
RANGE={1:((0,1),(-2,16),(0,1)),2:((0,1),(Fr(0),Fr(1,16)),(0,1))}; SHARES={1:16,2:1}
def tiles(boxes,rng):
    """boxes: list of 6-tuples; true if they are the cells of a product grid, each once, and the grid runs over rng without a gap"""
    if len(set(boxes))!=len(boxes): return 'a root box appears twice'
    edges=[]
    for d in range(3):
        iv=sorted({(b[2*d],b[2*d+1]) for b in boxes})
        if iv[0][0]!=rng[d][0] or iv[-1][1]!=rng[d][1]: return 'direction %d does not reach the ends'%d
        if any(a[1]!=b[0] for a,b in zip(iv,iv[1:])) or any(a>=b for a,b in iv): return 'gap or overlap in direction %d'%d
        edges.append(len(iv))
    if len(boxes)!=edges[0]*edges[1]*edges[2]: return 'grid %s, but %d boxes'%(edges,len(boxes))
    vol=sum((b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4]) for b in boxes); tot=1
    for a,b in rng: tot*=Fr(b)-Fr(a)
    return '' if vol==tot else 'volume %s of %s'%(vol,tot)
def main():
    nmin=int(sys.argv[1]); boxes={1:[],2:[]}; res={}; bad=[]
    for fn in sys.argv[2:]:
        for line in open(fn):
            w=line.split()
            if not w: continue
            if w[0]=='ROOT':
                if int(w[1])!=nmin: bad.append('other N in '+fn); continue
                boxes[int(w[2])].append(tuple(Fr(float.fromhex(a)) for a in w[3:9]))
            elif w[0]=='RESULT' and w[1]=='N':
                key=(int(w[4]),int(w[6]),int(w[8].rstrip(':')))
                if key in res: bad.append('share twice: %s'%(key,))
                res[key]=line.rstrip().endswith(' CLOSED') and 'NOT CLOSED' not in line and int(w[2])==nmin
    want={(c,i,m) for c,m in SHARES.items() for i in range(m)}
    if set(res)!=want: bad.append('shares missing or extra: %s'%sorted(set(res)^want)[:5])
    bad+=['open: %s'%(k,) for k,v in res.items() if not v]
    for c in (1,2):
        t=tiles(boxes[c],RANGE[c]) if boxes[c] else 'no boxes'; print('chart %d: %d closed root boxes, %s'%(c,len(boxes[c]),t or 'they tile the whole range'))
        if t: bad.append('chart %d: %s'%(c,t))
        elif tiles(boxes[c][1:],RANGE[c])=='' or tiles(boxes[c]+boxes[c][:1],RANGE[c])=='' or tiles([boxes[c][0][:1]+(boxes[c][0][1]*(1-Fr(1,2**52)),)+boxes[c][0][2:]]+boxes[c][1:],RANGE[c])=='': bad.append('control: a dropped, doubled or shortened box was not noticed')
    for b in bad: print('  ',b)
    print('RESULT N %d: %s, %d of %d shares CLOSED, %d root boxes'%(nmin,'NOT COMPLETE' if bad else 'COMPLETE',sum(res.values()),len(want),len(boxes[1])+len(boxes[2]))); return bool(bad)
sys.exit(main())
