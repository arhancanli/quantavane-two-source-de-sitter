# finite exact check of the list of relations: for charges 0 < w1 < w2 < w3 < w4 <= 14 the invariant components A_i^{jkl} are exactly the 24 components A_i^{i n+ n-}
# unless w4 = w1+w2+w3 or +-w1+-w2+-w3+-w4 = 0 (type R1) or 2w_m = +-w_n+-w_q (type R4); one R4 relation alone gives exactly two more components.
import itertools
bad=0; n=0; cnt={}
for w in itertools.combinations(range(1,15),4):
    we=[s*x for x in w for s in (1,-1)]; sl=[(i,t) for i in range(8) for t in itertools.combinations(range(8),3) if sum(we[j] for j in t)==we[i]]; ex=[x for x in sl if not (x[0] in x[1])]
    r1=sum(1 for s in itertools.product((1,-1),repeat=3) if w[0]+s[0]*w[1]+s[1]*w[2]+s[2]*w[3]==0)
    r4=sum(1 for m in range(4) for a,b in itertools.combinations([k for k in range(4) if k!=m],2) for s,t in itertools.product((1,-1),repeat=2) if 2*w[m]==s*w[a]+t*w[b])
    std=len(sl)-len(ex); n+=1; bad+=(std!=24) or (len(ex)!=8*r1+2*r4); cnt[r1,r4]=cnt.get((r1,r4),0)+1
print('charge sets',n,'violations',bad,'number of sets by (R1 relations, R4 relations):',dict(sorted(cnt.items()))); print('RESULT','ALL PASSED' if bad==0 else 'FAILED')
