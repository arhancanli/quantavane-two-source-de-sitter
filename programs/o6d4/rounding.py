"""Control of the interval arithmetic of first.cpp and second.cpp: their own functions (option -test) against exact rational arithmetic.  python3 rounding.py [number of operations, default 30000]
Random intervals with end points 0, denormal, tiny, ordinary, huge and infinite; +, -, *, quotient, powers 2 to 6, roots.  Sample points are the finite end points, inner points, and numbers beyond the largest double where an
end point is infinite.  Every exact result must lie in the computed interval.  first_flawed is first.cpp with a product that does not round outward at underflow; the test must see it."""
import os,random,subprocess,sys,math; from fractions import Fraction as Fr
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from search import build
random.seed(20261223); NOP=int(sys.argv[1]) if len(sys.argv)>1 else 30000; MX=1.7976931348623157e308; MD=5e-324
def num():
    t=random.random(); s=random.choice((-1,1))
    if t<.12: return 0.0
    if t<.20: return s*MD*random.randrange(1,2000)
    if t<.45: return s*math.ldexp(random.random()+.5,-random.randrange(400,1070))
    if t<.60: return s*math.ldexp(random.random()+.5,random.randrange(400,1024))
    if t<.66: return s*random.choice((1.0,2.0,.5,3.0,MX,2.2250738585072014e-308))
    if t<.72: return s*math.inf
    return s*math.ldexp(random.random()+.5,random.randrange(-30,30))
def iv():
    a,b=sorted((num(),num())); 
    if random.random()<.1 and not math.isinf(a): b=a
    if a==math.inf: a=1.0
    if b==-math.inf: b=-1.0
    return a+0.0,b+0.0
def pts(a,b):
    P=[]
    lo=Fr(a) if a!=-math.inf else None; hi=Fr(b) if b!=math.inf else None
    if lo is None: P+= [Fr(-10**420)] if hi is None or hi>=-10**420 else []; lo2=(hi if hi is not None else Fr(0))-1
    if hi is None: P+= [Fr(10**420)]; hi2=(lo if lo is not None else Fr(0))+1
    if lo is not None: P.append(lo)
    if hi is not None: P.append(hi)
    l_=lo if lo is not None else lo2; h_=hi if hi is not None else hi2
    P+= [l_+(h_-l_)*Fr(random.randrange(1,10**6),10**6)]
    if l_<0<h_: P+=[Fr(0),h_*Fr(1,10**9),l_*Fr(1,10**9)]
    return P
ops=[]; 
for _ in range(NOP):
    op=random.choice(('add','sub','mul','mul','div','div','pow','root','rootlow')); a,b=iv(); c,d=iv(); e=random.choice((2,2,3,4,5,6))
    if op=='root': b=abs(b); a=0.0
    if op=='rootlow': a=abs(a); a=1.0 if math.isinf(a) else a; b=max(a,abs(b))
    ops.append((op,a,b,c,d,e))
inp=''.join('%s %s %s %s %s %d\n'%(o,*(x.hex() if not math.isinf(x) else ('inf' if x>0 else '-inf') for x in (a,b,c,d)),e) for o,a,b,c,d,e in ops)
fh=lambda s:float.fromhex(s) if 'inf' not in s else float(s)
ins=lambda v,l,h:(l==-math.inf or (l!=math.inf and Fr(l)<=v)) and (h==math.inf or (h!=-math.inf and v<=Fr(h)))
verdict=[]
for name in ('first','second','first_flawed'):
    prog=build(name)
    L=subprocess.run([prog,'-test'],input=inp,capture_output=True,text=True).stdout.strip().split('\n'); assert len(L)==len(ops)+1,(prog,len(L)); fail={}; chk=0; sub=0; und=0; ex=None
    for (op,a,b,c,d,e),l in zip(ops,L):
        if l=='noinfo': continue
        lo,hi=map(fh,l.split()); A=pts(a,b); vals=[]
        if op in('add','sub','mul'):
            for x in A:
                for y in pts(c,d): v=x+y if op=='add' else x-y if op=='sub' else x*y; vals.append(v)
        elif op=='div': vals=[x/y for x in A for y in pts(c,d) if y!=0]
        elif op=='pow': vals=[x**e for x in A]
        elif op=='root': ok=hi==math.inf or (b!=math.inf and Fr(hi)**e>=Fr(b)); chk+=1; vals=[]
        elif op=='rootlow': ok=Fr(lo)**e<=Fr(a); chk+=1; vals=[]
        if op in('root','rootlow'):
            if not ok: fail[op]=fail.get(op,0)+1
            continue
        for v in vals:
            chk+=1; und+= v!=0 and abs(v)<Fr(1,2**1022)
            if not ins(v,lo,hi): fail[op]=fail.get(op,0)+1; ex=ex or (op,a,b,c,d,e,lo,hi); break
    print('%-13s operations %d, exact comparisons %d (exact value below 2^-1022 but not 0: %d), %s, violations %s'%(name,len(ops),chk,und,L[-1],fail or 0)); verdict.append(sum(fail.values()) if fail else 0)
    if ex: print('     first one:',ex)
print('RESULT violations: program 1 %d, program 2 %d | the flawed product is seen: %s'%(verdict[0],verdict[1],verdict[2]>0))
