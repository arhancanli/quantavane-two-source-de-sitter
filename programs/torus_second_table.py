"""The twelve-decimal table printed in paper/main.tex against torus_point60.txt, and its residual."""
import re
from flint import arb
from torus_second_equations import equations
from torus_second_points import A_,N,sizes
t=open('../paper/main.tex').read(); t=t[t.index('label{torustable}'):]; t=t[:t.index('end{tabular}')]; M={'\\alpha':'al','\\nu':'nu','c':'c','k':'k','q':'q','w':'w','t_4':'t4','t_6':'T'}
d={}
for n,v in re.findall(r'\$(\\?[a-zA-Z_]+(?:_\{?\d+\}?)?)=(-?\d+\.\d{12})\$',t):
    m=re.match(r'([HF])_\{(\d+)\}',n); d[m.group(1)+m.group(2) if m else M[n]]=v
d['T']=d['T'].lstrip('-') if d['T'][0]=='-' else '-'+d['T']
p={l.split('=')[0].strip():float(l.split('=')[1]) for l in open('torus_point60.txt') if '=' in l}
print('RESULT entries',len(d),'largest deviation from the 60-digit point %.1e'%max(abs(float(d[n])-p[n]) for n in N),'residual of the printed table %.1e'%sizes(equations(*A_([arb(d[n]) for n in N]),'A')[0]))
