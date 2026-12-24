# same_path_1.py OLD NEW : NEW differs from OLD in exactly two statements of close(): one that acts only for the shares in YS, and the box that is named when a part stays open.
# Undoing the two changes must give OLD byte for byte. So for every share not in YS the two programs take the same steps, and a CLOSED line of OLD holds for NEW.
import sys
OLDRET="return False,done,l[:,0]\n        l2,u1"
NEWRET="return False,done,l[:,np.argmax((wid.max(axis=0)<=1e-11)&~ysp)]\n        l2,u1"
RULE="        if sh in YS: n_=len(cm)-1; xi=r/n_; ysp=ysp|((lev<LV)&(mid<=.5*sum(comb(n_,s_)*xi**s_*(1-xi)**(n_-s_)*(cm[s_].a*np.ones(N))[i] for s_ in range(n_+1))))   # split p also where the coefficient is far below the polynomial\n"
YSL="YS=('a3_near2',)                                                     # shares with the second rule for splitting p (search order only)\n"
def forward(s):
    a="wid=(u-l)[:,i]; con=np.where(wid>1e-11"; b="LV=5; TAB={}"
    assert s.count(OLDRET)==1 and s.count(a)==1 and s.count(b)==1
    k=s.index("        ysp=(~(mid>0))&(lev<LV); "); assert s.index(a)>k; e=len("        ysp=(~(mid>0))&(lev<LV); ")
    return (s[:k]+"        ysp=(~(mid>0))&(lev<LV)\n"+RULE+"        "+s[k+e:]).replace(OLDRET,NEWRET).replace(b,YSL+b)
if __name__=='__main__':
    o,n=open(sys.argv[1]).read(),open(sys.argv[2]).read(); ok=forward(o)==n and n.count('YS')==2 and "YS=('a3_near2',)" in n
    print('RESULT same steps for every other share' if ok else 'RESULT DIFFERENT'); sys.exit(not ok)
