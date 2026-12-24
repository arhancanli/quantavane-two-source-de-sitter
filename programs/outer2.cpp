// Validated integration of (w, v, q, phat, R=r^2) in tau (equations (6) of CLAIM.md). Interval arithmetic in double, outward rounding.
// Modes: "strip R2 q0 q1 k1 k2 cw cv tol", "up", "point q R2", "cell".
#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdlib>
#include <cstring>
using std::array; using std::vector;
struct I{double a,b;};
static inline double dn(double x){return x-std::fabs(x)*2.3e-16-1e-300;} static inline double up(double x){return x+std::fabs(x)*2.3e-16+1e-300;}
static inline I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};} static inline I operator-(I x){return {-x.b,-x.a};} static inline I operator-(I x,I y){return {dn(x.a-y.b),up(x.b-y.a)};}
static inline I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return {dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s)))};}
struct Bad{int l; Bad(int x):l(x){ if(getenv("DBG")) printf("Bad at %d\n",x);} };
static inline I inv(I x){ if(!(x.a>0||x.b<0)) throw Bad(__LINE__); return {dn(1/x.b),up(1/x.a)}; }
static inline I C(double x){return {x,x};} static const I THIRD=inv(C(3)), SIXTH=inv(C(6));
static inline double mid(I x){return 0.5*(x.a+x.b);} static inline double mag(I x){return std::max(std::fabs(x.a),std::fabs(x.b));} static inline I hull(I x,I y){return {std::min(x.a,y.a),std::max(x.b,y.b)};}
static inline bool ok(I x){return std::isfinite(x.a)&&std::isfinite(x.b);}
const int n=5; typedef array<I,n> V5; typedef array<array<I,n>,n> M5;
struct Dl{I v; I d[n];}; // value and n derivatives
static inline Dl operator+(const Dl&x,const Dl&y){Dl r; r.v=x.v+y.v; for(int i=0;i<n;i++) r.d[i]=x.d[i]+y.d[i]; return r;}
static inline Dl operator-(const Dl&x,const Dl&y){Dl r; r.v=x.v-y.v; for(int i=0;i<n;i++) r.d[i]=x.d[i]-y.d[i]; return r;}
static inline Dl operator*(const Dl&x,const Dl&y){Dl r; r.v=x.v*y.v; for(int i=0;i<n;i++) r.d[i]=x.v*y.d[i]+x.d[i]*y.v; return r;}
static inline Dl operator*(const Dl&x,I c){Dl r; r.v=x.v*c; for(int i=0;i<n;i++) r.d[i]=x.d[i]*c; return r;}
static inline Dl addc(Dl x,I c){x.v=x.v+c; return x;} static inline I addc(I x,I c){return x+c;}
static inline void zero(I&x){x=C(0);} static inline void zero(Dl&x){x.v=C(0); for(auto&e:x.d) e=C(0);}
const int K=20;
// Taylor coefficients 0..K of the solution with initial value x0
template<class T> void series(const array<T,n>&x0,array<T,n>*c){
  static thread_local T a[K+1],m1[K+1],g[K+1]; c[0]=x0;
  auto conv=[&](auto f,auto h,int k){T s; zero(s); for(int j=0;j<=k;j++) s=s+f(j)*h(k-j); return s;};
  #define CC(i) [&](int j)->const T&{return c[j][i];}
  #define AA(z) [&](int j)->const T&{return z[j];}
  for(int k=0;k<K;k++){ I q=inv(C(k+1)); a[k]=c[k][0]+c[k][1]; m1[k]=conv(CC(0),AA(a),k); g[k]=c[k][2]-m1[k]*C(12);              // w+v, w(w+v), Q
    T vv=conv(CC(1),CC(1),k), vp=conv(CC(1),CC(3),k), Rg=conv(CC(4),AA(g),k), wR=conv(CC(0),CC(4),k);
    c[k+1][0]=(c[k][2]*SIXTH-m1[k])*q; T e=c[k][2]*C(-0.5)-vv; if(k==0) e=addc(e,C(1)); c[k+1][1]=e*q; c[k+1][2]=c[k][3]*q; c[k+1][3]=(vp+Rg)*q; c[k+1][4]=wR*C(2)*q; }
}
typedef array<Dl,n> D5;
static D5 seed(const V5&x,const M5*W){ D5 r; for(int i=0;i<n;i++){ r[i].v=x[i]; for(int j=0;j<n;j++) r[i].d[j]=W?(*W)[i][j]:C(i==j);} return r;}
static V5 field(const V5&x){ I w=x[0],v=x[1],q=x[2],p=x[3],R=x[4]; I m=w*(w+v); return {q*SIXTH-m,C(1)-v*v-C(0.5)*q,p,v*p+R*(q-C(12)*m),C(2)*w*R}; }
static M5 jac(const V5&x){ D5 s=seed(x,0); Dl w=s[0],v=s[1],q=s[2],p=s[3],R=s[4]; Dl m=w*(w+v); Dl F[5]={q*SIXTH-m,addc(q*C(-0.5)-v*v,C(1)),p,v*p+R*(q-m*C(12)),w*R*C(2)};
  M5 J; for(int i=0;i<n;i++) for(int j=0;j<n;j++) J[i][j]=F[i].d[j]; return J; }
struct Set{ V5 m; double B[n][n]; I e[n]; };                     // m + B e
static V5 box(const Set&s){ V5 r; for(int i=0;i<n;i++){ I t=s.m[i]; for(int j=0;j<n;j++) t=t+C(s.B[i][j])*s.e[j]; r[i]=t;} return r; }
static void frame(const vector<array<double,n>>&col,const double*sc,double B[n][n],I Bi[n][n]){ // columns (sorted by size) -> B = diag(sc) Q, enclosure of the inverse
  vector<array<double,n>> v; for(auto c:col){ for(int i=0;i<n;i++) c[i]/=sc[i]; v.push_back(c);} for(int i=0;i<n;i++){ array<double,n> u{}; u[i]=1e-30; v.push_back(u);} 
  std::stable_sort(v.begin(),v.end(),[](const auto&x,const auto&y){double p=0,q=0; for(int i=0;i<n;i++){p+=x[i]*x[i];q+=y[i]*y[i];} return p>q;});
  double q[n][n]; int k=0; for(auto&c:v){ if(k==n) break; double N0=0; for(double x:c) N0+=x*x; N0=std::sqrt(N0); if(!(N0>0)) continue; for(double&x:c) x/=N0;
    for(int rep=0;rep<3;rep++) for(int j=0;j<k;j++){ double s=0; for(int i=0;i<n;i++) s+=c[i]*q[i][j]; for(int i=0;i<n;i++) c[i]-=s*q[i][j]; }
    double N1=0; for(double x:c) N1+=x*x; N1=std::sqrt(N1); if(N1<1e-9) continue; for(int i=0;i<n;i++) q[i][k]=c[i]/N1; k++; }
  if(k<n) throw Bad(__LINE__); double del=0;
  for(int i=0;i<n;i++){ double r=0; for(int j=0;j<n;j++){ I s=C(i==j?-1:0); for(int l=0;l<n;l++) s=s+C(q[l][i])*C(q[l][j]); r=up(r+mag(s)); } del=std::max(del,r); } if(!(del<1e-6)) throw Bad(__LINE__); double eta=up(up(del/(1-del))*n*2);
  for(int i=0;i<n;i++) for(int j=0;j<n;j++){ B[i][j]=sc[i]*q[i][j]; Bi[i][j]=(C(q[j][i])+I{-eta,eta})*inv(C(sc[j])); }   // sc = powers of 2
}
static void scales(const V5&x,double*sc){ sc[0]=0.125; sc[1]=1; sc[2]=1; sc[3]=0.5; sc[4]=std::exp2(std::round(std::log2(std::max(0.01,mag(x[4]))))); }
// new set  c + G e  (G: n x k intervals, e: k intervals)
template<class Mt,class Et> Set reframe(const V5&c,const Mt&G,const Et&e,int k){ Set r; for(int i=0;i<n;i++) r.m[i]=C(mid(c[i])); vector<array<double,n>> col(k); for(int j=0;j<k;j++) for(int i=0;i<n;i++) col[j][i]=mid(G[i][j])*mag(e[j]);
  double sc[n]; scales(c,sc); I Bi[n][n]; frame(col,sc,r.B,Bi); for(int i=0;i<n;i++){ I t=C(0); for(int l=0;l<n;l++) t=t+Bi[i][l]*(c[l]-r.m[l]); for(int j=0;j<k;j++){ I s=C(0); for(int l=0;l<n;l++) s=s+Bi[i][l]*G[l][j]; t=t+s*e[j]; } r.e[i]=t; } return r; }
struct Der{ double B[n][n]; I E[n][3]; };
static void dmul(const M5&M,Der&D,const V5&x){ I G[n][n]; for(int i=0;i<n;i++) for(int j=0;j<n;j++){ G[i][j]=C(0); for(int l=0;l<n;l++) G[i][j]=G[i][j]+M[i][l]*C(D.B[l][j]); }
  vector<array<double,n>> col(n); for(int j=0;j<n;j++){ double s=0; for(int k=0;k<3;k++) s=std::max(s,mag(D.E[j][k])); for(int i=0;i<n;i++) col[j][i]=mid(G[i][j])*s; }
  Der r; double sc[n]; scales(x,sc); I Bi[n][n]; frame(col,sc,r.B,Bi); for(int i=0;i<n;i++) for(int k=0;k<3;k++){ I t=C(0); for(int j=0;j<n;j++){ I s=C(0); for(int l=0;l<n;l++) s=s+Bi[i][l]*G[l][j]; t=t+s*D.E[j][k]; } r.E[i][k]=t; } D=r; }
static V5 step(Set&s,double h,Der*D,V5*Zo=nullptr,M5*Mo=nullptr){ // returns the box after the step
  V5 X=box(s),Z=X; I T={0,h}; bool good=false; double z0[n]; scales(X,z0); V5 F=field(X); for(int i=0;i<n;i++){ I g=T*F[i]; double w=0.02*h*z0[i]+0.05*mag(g); Z[i]=X[i]+I{g.a-w,g.b+w}; }
  for(int it=0;it<60&&!good;it++){ F=field(Z); good=true; V5 Y; for(int i=0;i<n;i++){ Y[i]=X[i]+T*F[i]; if(!ok(Y[i])) throw Bad(__LINE__); if(!(Y[i].a>=Z[i].a&&Y[i].b<=Z[i].b)) good=false; } if(!good) for(int i=0;i<n;i++) if(!(Y[i].a>=Z[i].a&&Y[i].b<=Z[i].b)){ I u=hull(Y[i],Z[i]); double w=0.1*(u.b-u.a); Z[i]={u.a-w,u.b+w}; } else Z=Y; }
  if(!good) throw Bad(__LINE__);
  // |exp(int A) - 1| in scaled coordinates x_i = sc_i xi_i (sc = powers of 2)
  M5 A=jac(Z); double sc[n]; scales(X,sc); double S[n][n],P[n][n],E[n][n]; double nr=0; for(int i=0;i<n;i++){ double r=0; for(int j=0;j<n;j++){ S[i][j]=up(up(h*mag(A[i][j]))*(sc[j]/sc[i])); r=up(r+S[i][j]); P[i][j]=S[i][j]; E[i][j]=S[i][j]; } nr=std::max(nr,r); }
  if(!(nr<10)) throw Bad(__LINE__);
  for(int k=2;k<=40;k++){ double q[n][n]; for(int i=0;i<n;i++) for(int j=0;j<n;j++){ double t=0; for(int l=0;l<n;l++) t=up(t+up(P[i][l]*S[l][j])); q[i][j]=up(t/k); } for(int i=0;i<n;i++) for(int j=0;j<n;j++){ P[i][j]=q[i][j]; E[i][j]=up(E[i][j]+q[i][j]); } }
  double pm=0; for(int i=0;i<n;i++){ double r=0; for(int j=0;j<n;j++) r=up(r+P[i][j]); pm=std::max(pm,r);} double tail=up(pm*2); // rows of sum_{k>40} S^k/k! are <= |P_40| sum_j (nr/41)^j <= 2 |P_40|
  M5 W; for(int i=0;i<n;i++) for(int j=0;j<n;j++){ double w=up(up(E[i][j]+tail)*(sc[i]/sc[j])); W[i][j]=C(i==j)+I{-w,w}; }
  if(Zo) *Zo=Z; if(Mo) for(int i=0;i<n;i++) for(int j=0;j<n;j++){ I t=C(0); for(int l=0;l<n;l++) t=t+A[i][l]*W[l][j]; (*Mo)[i][j]=C(i==j)+T*t; }   // states and flow derivative at all times in [0,h]
  static thread_local V5 cm[K+1],cz[K+1]; static thread_local D5 dx[K+1],dz[K+1]; series<I>(s.m,cm); series<I>(Z,cz); series<Dl>(seed(X,0),dx); series<Dl>(seed(Z,&W),dz);
  V5 c; M5 M; I H=C(h); for(int i=0;i<n;i++){ I t=cz[K][i]; for(int k=K-1;k>=0;k--) t=t*H+cm[k][i]; c[i]=t; for(int j=0;j<n;j++){ I u=dz[K][i].d[j]; for(int k=K-1;k>=0;k--) u=u*H+dx[k][i].d[j]; M[i][j]=u; } }
  I G[n][n]; for(int i=0;i<n;i++) for(int j=0;j<n;j++){ G[i][j]=C(0); for(int l=0;l<n;l++) G[i][j]=G[i][j]+M[i][l]*C(s.B[l][j]); }
  s=reframe(c,G,s.e,n); V5 Xn=box(s); for(int i=0;i<n;i++) if(!ok(Xn[i])) throw Bad(__LINE__); if(D) dmul(M,*D,Xn); return Xn; }
#include "poly.h"
template<class T> T poly(const I*c,T x,T one){ T r=one*c[DEG]; for(int k=DEG-1;k>=0;k--) r=r*x+one*c[k]; return r; }
// (q,w,v,R) -> state; derivatives in slots 0,1,2,(3)
static D5 statemap(I q,I w,I v,I R){ auto S=[&](I x,int k){Dl d; zero(d); d.v=x; if(k>=0) d.d[k]=C(1); return d;}; auto rec=[&](Dl x){Dl r; r.v=inv(x.v); for(int i=0;i<n;i++) r.d[i]=-(x.d[i]*r.v*r.v); return r;};
  Dl q_=S(q,0),w_=S(w,1),v_=S(v,2),R_=S(R,3),o=S(C(1),-1); Dl B=o-w_*(w_*C(3)+v_*C(2)); Dl p=(q_-q_*q_*C(0.25)-R_*B*C(3))*rec(v_); D5 r={w_,v_,q_,p,R_}; return r; }
enum{OPEN=0,DOWN,UPZ,UPP,STRIP};
static int test(const V5&x){ I w=x[0],v=x[1],q=x[2],p=x[3]; I B=C(1)-w*(C(3)*w+C(2)*v),Q=q-C(12)*(w*(w+v));
  if(!(w.a>0)) return OPEN;
  if(Q.a>0) return UPZ;                                                // Theorem 3: the region B>0>Q has been left through Q=0 (or B=0 before)
  if(B.b<0) return DOWN;                                               // Theorem 3
  if(B.a>0&&Q.b<0&&(p+w*q).b<0&&q.a>=0) return DOWN;                   // Lemma 2(b)
  return OPEN; }
struct Con{ double be=0,m=0,mu=1e300,k=0,j=0,r2=0; int cells=0; double qa=1e9,qb=-1e9; };
static long NC[5],NST;
// one cell: q in [qa,qb] (mode 0: R=.16) or R in [qa,qb] (mode 1: q=1); a in av*[a0,a1], b in aw*[b0,b1]
struct Par{ double t2,k1,k2,aw,av,tol,shift; double aw0=0.08,av0=0.02; };
static int cell(int mode,I p,I a,I b,const Par&P,Con*con){ Dl one; zero(one); one.v=C(1); Dl x; zero(x); x.v=p; x.d[0]=C(1);
  Dl Wd=poly(mode?WR:Wq,x,one),Vd=poly(mode?VR:Vq,x,one); I pm=C(mid(p)); I W0=poly(mode?WR:Wq,pm,C(1)),V0=poly(mode?VR:Vq,pm,C(1)); double am=mid(a),bm=mid(b);
  I dp=p-pm; I w=W0+Wd.d[0]*dp+b,v=V0+Vd.d[0]*dp+a; I R16=C(16)*inv(C(100)); I q=mode?C(1):p,R=mode?p:R16;
  D5 J=statemap(q,w,v,R),c=statemap(mode?C(1):pm,W0+C(bm),V0+C(am),mode?pm:R16);
  array<array<I,n>,n> G; for(int i=0;i<n;i++){ G[i][0]=J[i].d[mode?3:0]+J[i].d[1]*Wd.d[0]+J[i].d[2]*Vd.d[0]; G[i][1]=J[i].d[1]; G[i][2]=J[i].d[2]; }
  I e[3]={dp,b-C(bm),a-C(am)}; V5 cc; for(int i=0;i<n;i++) cc[i]=c[i].v; Set s=reframe(cc,G,e,3); Der D; 
  { vector<array<double,n>> col(3); for(int j=0;j<3;j++) for(int i=0;i<n;i++) col[j][i]=mid(J[i].d[j]); double sc[n]; scales(cc,sc); I Bi[n][n]; frame(col,sc,D.B,Bi); for(int i=0;i<n;i++) for(int k=0;k<3;k++){ I t=C(0); for(int l=0;l<n;l++) t=t+Bi[i][l]*J[l].d[k]; D.E[i][k]=t; } }
  V5 X=box(s); double R2=P.t2; int r=test(X),ns=0; V5 Z; M5 Mt; bool cross=false;
  while(!r){ if(++ns>400) return OPEN; double h=0.14/(1+0.8*X[4].b); if(!mode&&con&&X[4].b*std::exp(2.2*h*X[0].b)>=R2){ if(!(X[4].b<R2)) return OPEN; double h1=std::log(0.9998*R2/X[4].b)/(2.1*X[0].b); if(h1>2e-4) h=std::min(h,h1); else { h=1.15*std::log(R2/X[4].a)/(2*X[0].a)+1e-6; if(!(h<0.1)) return OPEN; cross=true; } }
    if(!mode&&!con&&X[4].a>64) return OPEN;
    if(getenv("DBG")&&NST%4==1) printf("R [%.4f,%.4f] w [%.5f,%.5f] q [%.5f,%.5f] p [%.5f,%.5f]\n",X[4].a,X[4].b,X[0].a,X[0].b,X[2].a,X[2].b,X[3].a,X[3].b);
    NST++; Der D0=D; X=step(s,h,mode?nullptr:&D,cross?&Z:nullptr,cross?&Mt:nullptr); if(cross){ if(!(X[4].a>R2)) return OPEN; D=D0; break; } r=test(X); if(!r&&(X[0].b-X[0].a>0.3||X[4].b-X[4].a>0.6*X[4].a)) return OPEN; }
  if(r) return r; if(mode||!con) return OPEN;
  // strip: all states at r^2 = R2 lie in Z (with R = R2), derivatives in Mt * D
  Z[4]=C(R2); I w2=Z[0],v2=Z[1],f=w2*w2,B=C(1)-w2*(C(3)*w2+C(2)*v2),Q=Z[2]-C(12)*(w2*(w2+v2)),N=C(-2)*v2*w2; if(!(w2.a>0&&N.a>0&&B.a>0&&Q.b<0&&(Z[2].a>=0||Z[3].b<0))) return OPEN;
  // derivative of w, B, Q at fixed r along the cone: covector times flow derivative times frame first (keeps the cancellations), then the interval part
  I cone[3]={C(1),Wd.d[0]+I{-P.k1,P.k1},Vd.d[0]+I{-P.k2,P.k2}}; I ec[n]; for(int j=0;j<n;j++){ ec[j]=C(0); for(int k=0;k<3;k++) ec[j]=ec[j]+D.E[j][k]*cone[k]; }
  V5 F=field(Z); I iR=inv(F[4]); auto along=[&](I cw,I cv,I cq){ I c[n]={cw,cv,cq,C(0),-((cw*F[0]+cv*F[1]+cq*F[2])*iR)}; I t=C(0); for(int j=0;j<n;j++){ I u=C(0); for(int i=0;i<n;i++){ I s2=C(0); for(int l=0;l<n;l++) s2=s2+Mt[i][l]*C(D.B[l][j]); u=u+c[i]*s2; } t=t+u*ec[j]; } return t; };
  I dw=along(C(1),C(0),C(0)), dB=along(-(C(6)*w2+C(2)*v2),C(-2)*w2,C(0)), dQ=along(C(-12)*(C(2)*w2+v2),C(-12)*w2,C(1)); I dl=dQ*inv(Q)-dB*inv(B), dg=C(2)*dw*inv(w2), phi=inv(f), dbe=(dB-B*dg)*phi;
  if(getenv("DBG")) printf("r2: f [%.4f,%.4f] B [%.5f,%.5f] Q [%.5f,%.5f] dl [%.4g,%.4g] dg [%.4g,%.4g] db [%.4g,%.4g]\n",f.a,f.b,B.a,B.b,Q.a,Q.b,dl.a,dl.b,dg.a,dg.b,dbe.a,dbe.b);
  if(!(dl.b<0)) return OPEN; dl=-dl;   // l decreases with q
  if((C(mag(dg))*inv(dl)).b>P.aw0||(C(mag(dbe))*inv(dl)).b>P.av0) return OPEN;   // cell too large: halve it
  con->be=std::max(con->be,(B*phi).b); con->m=std::max(con->m,phi.b); con->mu=std::min(con->mu,(Z[4]*phi).a); con->k=std::max(con->k,(C(mag(dg))*inv(dl)).b); con->j=std::max(con->j,(C(mag(dbe))*inv(dl)).b); con->cells++; con->r2=R2; con->qa=std::min(con->qa,p.a); con->qb=std::max(con->qb,p.b); return STRIP; }
static bool lemmaC(const Con&c,bool pr){ // is there K, k, j with all conditions of Lemma C ?
  for(double KK=1.0;KK<6;KK+=0.05){ I b1=C(c.be),m0=C(up(std::max(1.0,c.m)*up(std::exp(KK*c.be)*(1+1e-14)))),nm=C(3)-m0-b1,mu0=C(dn(c.mu*dn(std::exp(-KK*c.be)*(1-1e-14)))); I nn=nm-C(2)*b1; if(!(b1.b<1&&nn.a>0&&mu0.a>4.000001)) continue; if(!((C(KK)*(C(1)-b1)).a>=1&&(C(KK)*nn).a>=2)) continue; if(!((mu0-C(4)*(C(1)+b1)).a>0)) continue;
    I J=C(6)*inv(mu0-C(1)); if(!((C(3)-C(up(std::exp((J*THIRD).b)*(1+1e-14)))*(C(1)+b1+C(.5)*J)).a>0)) continue; I c2=mu0-C(4),ni=inv(nm);
    for(double k=c.k;k<1.2;k+=0.01) for(double j=c.j;j<0.8;j+=0.005){ I k_=C(k),j_=C(j); I a1=C(1)-k_*(mu0*inv(c2)+m0*ni)-j_*ni, a2=C(1)-C(3)*b1*ni*ni-k_*(m0*ni+C(3)*m0*b1*ni*ni*ni)-j_*((m0+b1)*ni*ni+C(3)*b1*ni*ni*ni);
      auto mx=[](I x,I y){return I{std::max(x.a,y.a),std::max(x.b,y.b)};}; I a0=k_*m0*mx(C(1),C(2)*ni*(C(1)+(m0+C(2)*b1)*ni))+j_*mx(C(1),C(4)*ni+C(2)*m0*ni*ni+C(4)*b1*ni*ni);
      auto T=[&](I A,I B,I D){ return A.a>0&&B.a>0&&(D.b<0||(C(4)*c2*A*B-D*D).a>0); };
      if(T(a1,a2,a0)&&T(k_*a1,k_*a2-C(2)*ni*(j_+b1),j_+k_*a0)&&T(j_*a1,j_*(C(1)-C(3)*b1*ni)+j_*a2-b1*(C(1)+C(2)*b1*ni)-b1*m0*k_*ni,j_*a0+b1*m0*k_-j_*(C(1)-C(2)*b1))){ if(pr) printf("  Lemma C holds with K=%.2f k=%.4f j=%.4f\n",KK,k,j); return true; } } }
  return false; }
static bool rec(int mode,I p,I a,I b,const Par&P,Con*con,double qs0,double qs1,int depth){ int r=0; bool instrip=con&&p.b>qs0&&p.a<qs1; try{ r=cell(mode,p,a,b,P,instrip?con:nullptr);}catch(Bad&){r=0;}
  if(r){ NC[r]++; return true; } double wp=300*(p.b-p.a),wb=450*(b.b-b.a),wa=150*(a.b-a.a);
  if(depth<=0){ NC[0]++; if(NC[0]<8) printf("  OPEN mode %d p [%.6f,%.6f] a %.1e b %.1e\n",mode,p.a,p.b,mid(a),mid(b)); return false; }
  if(NC[0]>50) return false;
  if(wp>=wb&&wp>=wa){ double m=mid(p); return rec(mode,{p.a,m},a,b,P,con,qs0,qs1,depth-1)&rec(mode,{m,p.b},a,b,P,con,qs0,qs1,depth-1); }
  if(wb>=wa){ double m=mid(b); return rec(mode,p,a,{b.a,m},P,con,qs0,qs1,depth-1)&rec(mode,p,a,{m,b.b},P,con,qs0,qs1,depth-1); }
  double m=mid(a); return rec(mode,p,{a.a,m},b,P,con,qs0,qs1,depth-1)&rec(mode,p,{m,a.b},b,P,con,qs0,qs1,depth-1); }
int main(int c,char**v){ setbuf(stdout,0); auto arg=[&](int i,double d){return c>i?atof(v[i]):d;};
  if(c>1&&!strcmp(v[1],"cell")){ Par P{arg(4,4.8),.018,.03,2e-4,1e-4,1e-3,0}; double A=arg(5,1e-9),W=arg(6,1e-9); Con con; int r=0; try{ r=cell(0,{arg(2,.52),arg(3,.525)},{-A,A},{-W,W},P,&con);}catch(Bad&b){ printf("Bad line %d ",b.l);} printf("code %d steps %ld be %.4g m %.4g mu %.4g k %.4g j %.4g\n",r,NST,con.be,con.m,con.mu,con.k,con.j); if(con.cells) printf(lemmaC(con,true)?"":"  Lemma C does not hold\n"); return 0; }
  if(c>1&&!strcmp(v[1],"point")){ double q=arg(2,.6427),t2=arg(3,4.8); Par P{t2,arg(5,.03),arg(6,.1),0,0,0,arg(4,.25)}; Con con; int r=cell(0,{q,q},C(0),C(0),P,&con); printf("code %d be %.4g m %.5g mu %.5g k %.4g j %.4g r2 %.5g steps %ld\n",r,con.be,con.m,con.mu,con.k,con.j,con.r2,NST); return 0; }
  if(c>1&&!strcmp(v[1],"strip")){ Par P{arg(2,4.8),arg(5,.018),arg(6,.03),arg(7,2e-4),arg(8,1e-4),arg(9,1e-3),.12}; Con con; double qlo=arg(10,.3199),qhi=1.0; bool g=true; int NQ=40; for(int i=0;i<NQ;i++){ I p={qlo+(qhi-qlo)*i/NQ,qlo+(qhi-qlo)*(i+1)/NQ}; double S=up(up(p.b+0.48000001)),S4=up(S*S*S*S*(1+1e-14)); double A=up(P.av*S4),W=up(P.aw*S4); g&=rec(0,p,{-A,A},{-W,W},P,&con,arg(3,.6415),arg(4,.646),(int)arg(9,30)); if(getenv("DBG")) printf("i %d q %.4f: down %ld up %ld strip %ld open %ld steps %ld | be %.4g m %.4g mu %.4g k %.4g j %.4g\n",i,p.a,NC[1],NC[2],NC[4],NC[0],NST,con.be,con.m,con.mu,con.k,con.j); }
    printf("cells down %ld up(Z) %ld up(P) %ld strip %ld open %ld steps %ld\n",NC[1],NC[2],NC[3],NC[4],NC[0],NST); printf("strip q in [%.6f,%.6f]: beta1 %.5f m1 %.5f mu1 %.4f k %.5f j %.5f r2 %.5f\n",con.qa,con.qb,con.be,con.m,con.mu,con.k,con.j,con.r2); bool L=con.cells&&lemmaC(con,true); printf("RESULT outer strip %s\n",g&&L?"PASSED":"FAILED"); return g&&L?0:1; }
  if(c>1&&!strcmp(v[1],"part")){ // part R2 q0 q1 k n : the part k of n of the strip region [q0,q1] with the full tube; proposals for one job of the public machine
    Par P{arg(2,10),.018,.03,2e-4,1e-4,0,0}; Con con; double q0=arg(3,.6425),q1=arg(4,.6465),A=1.7e-4,W=3.4e-4; int k=(int)arg(5,0),N=(int)arg(6,64); I p={q0+(q1-q0)*k/N,q0+(q1-q0)*(k+1)/N}; bool g=rec(0,p,{-A,A},{-W,W},P,&con,q0,q1,(int)arg(7,30));
    printf("q [%.6f,%.6f] down %ld up %ld strip %ld open %ld steps %ld be %.4g m %.4g mu %.4g k %.4g j %.4g\n",p.a,p.b,NC[1],NC[2],NC[4],NC[0],NST,con.be,con.m,con.mu,con.k,con.j); bool L=!con.cells||lemmaC(con,true); printf("RESULT part %s\n",g&&L?"PASSED":"FAILED"); return g&&L?0:1; }
  if(c>1&&!strcmp(v[1],"up")){ Par P{3,.03,.1,arg(2,2e-4),arg(3,1e-4),arg(4,1e-3),.12}; bool g=true; for(int i=0;i<16;i++){ I p={0.16*i/16,i==15?0.1600001:0.16*(i+1)/16}; double S=up(1.0000001+3*p.b),S4=up(S*S*S*S*(1+1e-14)),A=up(P.av*S4),W=up(P.aw*S4); g&=rec(1,p,{-A,A},{-W,W},P,nullptr,0,0,40); } printf("cells up(Z) %ld up(P) %ld down %ld open %ld steps %ld\nRESULT outer up %s\n",NC[2],NC[3],NC[1],NC[0],NST,g?"PASSED":"FAILED"); return g?0:1; }
  return 2; }
