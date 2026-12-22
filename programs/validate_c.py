"""Program C on every solution printed in appendix C of arXiv:2201.04152.
usage: validate_c.py text.txt , where text.txt is the text of the pdf, one line '=== PAGE n' before each page (made for instance with pypdf)."""
import re,sys
from equations_c import *
txt=open(sys.argv[1]).read(); txt=txt[txt.index('C.1 De Sitter'):]; txt=re.sub(r'\n(\d+\n)?=== PAGE \d+','',txt).replace('−','-').replace('\u2212','-').replace('m∗ + ','m∗+ ')
heads=list(re.finditer(r'^([sm]∗?[+0\-] ?\n?(?:∗ )?\d+[^\n]*)\n(?=I = 1)',txt,re.M)); n=0; worst={}
for i,h in enumerate(heads):
    b=txt[h.end():heads[i+1].start() if i+1<len(heads) else len(txt)]; nm=h.group(1).replace(' ','').strip(); one=' '.join(b.split())
    sets={int(k):v for k,v in re.findall(r'I = (\d) ?: (\d+)',one)}; T={int(k):float(v) for k,v in re.findall(r'T10\[(\d)\] = (-?[\d.]+)',one)}
    f={};H={};F={}
    for s,idx,v in re.findall(r'(F\d|H|f)\[([\d, ]+)\] = (-?\d*\.?\d+)',one):
        k=tuple(int(x) for x in idx.split(','))
        if s=='f': f[k]=float(v)
        elif s=='H': H[k]=float(v)
        else: F.setdefault(int(s[1]),{})[k]=float(v)
    num=lambda v:float(re.sub(r' ?· ?10','e',v))   # powers of ten, then aliases such as f[2,4,5] = -f[1,3,5]
    for k,v in re.findall(r'T10\[(\d)\] = (-?[\d.]+ · 10-?\d+)',one): T[int(k)]=num(v)
    for a,i,v in re.findall(r'(F\d|H|f)\[([\d, ]+)\] = (-?[\d.]+ · 10-?\d+)',one):
        (f if a=='f' else H if a=='H' else F.setdefault(int(a[1]),{}))[tuple(int(x) for x in i.split(','))]=num(v)
    for _ in range(3):
        for a,i,sg,j in re.findall(r'(F\d|H|f|T10)\[([\d, ]+)\] = (-?)(?:F\d|H|f|T10)\[([\d, ]+)\]',one):
            D=f if a=='f' else H if a=='H' else T if a=='T10' else F.setdefault(int(a[1]),{}); key=lambda q:tuple(int(x) for x in q.split(',')) if a!='T10' else int(q)
            if key(j) in D: D[key(i)]=(-1 if sg else 1)*D[key(j)]
    m=re.search(r'F0 = (-?\d*\.?\d+)',one)
    if m: F[0]={():float(m.group(1))}
    m=re.search(r'R4 = (-?[\d.]+(?: ?· ?10-?\d+)?)',one); R4=float(m.group(1)) if m else 0.0
    m6=re.search(r'R6 = (-?[\d.]+)',one)
    src=[(len(sets[k])+3,tuple(map(int,sets[k])),T.get(k,0.0)) for k in sorted(sets)]
    r,inv=residuals(f,H,F,src,R4); sc=max(abs(x) for x in list(T.values())); dv=max([abs(r[k]) for k in r if k[:4]=="dvol"]+[0]); w=max((k for k in r if k[:4]!="dvol"),key=lambda k:abs(r[k]))
    rp=max(abs(x-y) for A,B in zip(ricci(anti(f)),ricci_paper(anti(f))) for x,y in zip(A,B))
    nO=len(nm)-len(re.sub(r'\d','',nm)); worst[nm]=abs(r[w])/sc; n+=1
    print('%-9s p=%s maxT %.3g R4 %.5g | max|res| %.1e (%s) rel %.1e | R6 %.5g printed %s | dvol_perp separately %.0e | Ricci two ways %.0e'%(nm,''.join(str(s[0]) for s in src),sc,R4,abs(r[w]),w,abs(r[w])/sc,inv['R6'],m6 and m6.group(1),dv,rp))
print('RESULT solutions',n,'with rel residual > 5e-5:',[k for k,v in worst.items() if v>5e-5])
