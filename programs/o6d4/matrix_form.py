"""O6-planes along e1,e2,e3, D4-branes along a unit vector d of <e4,e5,e6>: from matrices to fields (module).
E^k = (1/2) eps^{kij}[e_{3+i},e_{3+j}] = sum_a B[a][k] e_a, P = B^T B, eps_k the dual basis, Z_n = (1/2) eps_{nij} e^{3+i}e^{3+j}, Y_r = (1/2) eps_{rij} eps_i eps_j;
[E^k,e_l] = eps^{kmp} Q_{pl} e_m, [E^k,E^l] = -eps^{klp} Q_{pn} E^n;  F2 = phi_{ik} e^{3+i} eps_k, H = h e456 + H_{jr} e^{3+j} Y_r, F4 = chi_{nr} Z_n Y_r, F6 = f e456 eps_1 eps_2 eps_3."""
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,os.path.dirname(HERE)]
import equations_a as EA, random
from fractions import Fraction as Fr
r3=range(3); eps=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
mm=lambda A,B:[[sum(A[i][k]*B[k][j] for k in r3) for j in r3] for i in r3]; tp=lambda A:[list(x) for x in zip(*A)]; tr=lambda A:sum(A[i][i] for i in r3); lc=lambda *a:[[sum(c*M[i][j] for c,M in a) for j in r3] for i in r3]
I=[[Fr(int(i==j)) for j in r3] for i in r3]; cof=lambda A:[[A[(i+1)%3][(j+1)%3]*A[(i+2)%3][(j+2)%3]-A[(i+1)%3][(j+2)%3]*A[(i+2)%3][(j+1)%3] for j in r3] for i in r3]
det3=lambda A:sum(A[0][j]*cof(A)[0][j] for j in r3); inv3=lambda A:lc((1/det3(A),tp(cof(A)))); vec=lambda A,v:[sum(A[i][j]*v[j] for j in r3) for i in r3]; dot=lambda u,v:sum(x*y for x,y in zip(u,v))
rnd=lambda:Fr(random.choice((-1,1))*random.randint(1,9),random.randint(1,5)); mat=lambda:[[rnd() for _ in r3] for _ in r3]
def fields(B,Q,phi,chi,f6,F0,t):
    """brackets and fluxes in the orthonormal frame, with H from the Bianchi identity of F2: F0 H = tr(phi)Q - phi Q - Q phi^T, F0 h = tr(phi) - t"""
    Bi=inv3(B); f={}; put=lambda a,b,c,v:f.__setitem__((a,b,c),f.get((a,b,c),0)+v)
    for a in r3:
        for i,j in ((0,1),(0,2),(1,2)): put(a+1,i+4,j+4,sum(eps(i,j,k)*B[a][k] for k in r3))
    for i in r3:
        for b in r3:
            for l in r3: put(i+4,b+1,l+4,sum(eps(k,i,p)*Q[p][l]*Bi[k][b] for k in r3 for p in r3))
    for a in r3:
        for b,c in ((0,1),(0,2),(1,2)): put(a+1,b+1,c+1,-sum(eps(k,l,p)*Q[p][n]*Bi[k][b]*Bi[l][c]*B[a][n] for k in r3 for l in r3 for p in r3 for n in r3))
    e,ek,Z,Y=basis(Bi); H=lc((1/F0,lc((tr(phi),Q),(-1,mm(phi,Q)),(-1,mm(Q,tp(phi)))))); h=(tr(phi)-t)/F0
    vol=EA.wedge({(4,5,6):f6},EA.wedge(EA.wedge(ek[0],ek[1]),ek[2])); return f,EA.add(lin(H,e,Y),{(4,5,6):h}),{0:{():F0},2:lin(phi,e,ek),4:lin(chi,Z,Y),6:vol},H,h
def basis(Bi):
    ek=[{(a+1,):Bi[k][a] for a in r3} for k in r3]; one=Bi[0][0]/Bi[0][0]; e=[{(i+4,):one} for i in r3]; st=lambda v,k:EA.wedge(v[(k+1)%3],v[(k+2)%3]); return e,ek,[st(e,k) for k in r3],[st(ek,k) for k in r3]
def lin(M,X,Y):
    S={}
    for i in r3:
        for j in r3: S=EA.add(S,EA.wedge(X[i],Y[j]),M[i][j])
    return S
def sources(t,T,d): return [(6,{(i,i):t/t for i in (1,2,3)},'O6',t),(4,{(i+4,j+4):d[i]*d[j] for i in r3 for j in r3 if i<=j},'D4',-T)]
def einstein(f,H,Fs,src,half):
    """Ric - right side of the Einstein equation of the paper, 6x6 matrix; also the Ricci tensor"""
    R=EA.Alg(6,f).ricci(half); H=EA.form(H); Fs={q:EA.form(F) for q,F in Fs.items()}; tot=half*half*(sum(s[3] for s in src)+sum(EA.ip(F,F) for F in Fs.values())); E={}
    for i in range(1,7):
        for j in range(i,7): E[i,j]=E[j,i]=R[i,j]-half*EA.ip(EA.contr(i,H),EA.contr(j,H))-half*sum(EA.ip(EA.contr(i,F),EA.contr(j,F)) for q,F in Fs.items() if q)-half*sum(s[3]*s[1].get((i,j),0) for s in src)+(tot if i==j else 0)
    return E,{(i,j):R[min(i,j),max(i,j)] for i in range(1,7) for j in range(1,7)}
