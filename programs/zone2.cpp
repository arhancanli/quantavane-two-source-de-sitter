// Limit problem, part r^2 >= 0.16: (a) cells outside the window [qa,qb]: the end is not flat; (b) cells inside: tests (F3), (F4) of Lemma O2 along the solution with functions c, c3 constructed on the way ((F5), (F6)),
// up to a point with p < 0, h < 2, r^2 >= 1/2 (Lemma O1). Validated Taylor integration of (6) in tau; the integrator is the one of outer2.cpp. Usage: s2_zone2 qa qb Nlow Nwin Nhigh depth [control]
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
static long NC[6],NST; static double RMN=1e9,RMX=0,M3=1e9,M4=1e9,M4n=1e9,CMX=0,C3MX=0; static double RC=0; static double CSTART=0.048,C3START=0.24;
static inline I mn0(I x){return {std::min(x.a,0.),std::min(x.b,0.)};} static inline I mx0(I x){return {std::max(x.a,0.),std::max(x.b,0.)};}
struct Tst{ double c,c3; bool ok=true; int ph=0; };
// one step: Z encloses all states of the step (length h in tau); c, c3 are linear in tau on the step. dc/dtau >= w(1/6+c3) - c w(2-sigma), dc3/dtau >= w(7-2sigma)/6 - c3 w(1+nu) + c w(2-h)_+/f, nu = max(0,12/q-6) (Lemma O3)
static void tests(const V5&Z,double h,Tst&t){ I w=Z[0],v=Z[1],q=Z[2],p=Z[3],R=Z[4]; I iw=inv(w),f=w*w; I x=q*iw;                                // x = q/w
  I w2s=C(2)*(w+v)-x*SIXTH;                                    // w(2-sigma)
  I w7=C(3)*w+C(2)*w2s;                                         // w(7-2sigma)
  I nu={0,0}; { I u=C(12)*inv(q)-C(6); nu=mx0(u); } I w1n=w*(C(1)+nu);
  I pi=p*iw,Pt=C(6)*R-pi; I h6=pi+C(7)*q+C(4)*v*x-x*x*THIRD-C(12);  // 6(h-2); also = pi+7q-12(1-v^2)-(x-6v)^2/3
  I d=x-C(6)*v; I dd=d*d; if(d.a<=0&&d.b>=0) dd.a=0; I h6b=pi+C(7)*q-C(12)*(C(1)-v*v)-dd*THIRD; h6={std::max(h6.a,h6b.a),std::min(h6.b,h6b.b)};
  I hf=h6*SIXTH*iw;                                             // w (h-2)/f
  if(R.a<=1.2&&!(p.a>0&&v.a>0)){ t.ok=false; return; }           // role of x_1 (Lemma O3, nu)
  if(t.ph==0&&h6.b<0&&Pt.a>0){ t.ph=1; RC=std::max(RC,R.b); }
  if(t.ph==1){ if(!(h6.b<0&&Pt.a>0)) t.ok=false; return; }
  if(!(R.b<1.2)){ t.ok=false; return; }
  double c0=t.c,k0=t.c3,g=0,g3=0; for(int it=0;it<30;it++){      // slopes g, g3 with c in [c0,c0+gh] (or reversed)
    I cc=hull(C(c0),C(c0)+C(g)*C(h)),kk=hull(C(k0),C(k0)+C(g3)*C(h)); double n1=(w*(SIXTH+kk)-cc*w2s).b,n3=(w7*SIXTH-kk*w1n+cc*mx0(-hf)).b; double e=1e-4;
    if(k0+(n3+e)*h<0.1667) n3=(0.1667-k0)/h; if(c0+(n1+e)*h<1e-4) n1=(1e-4-c0)/h; if(g>=n1&&g3>=n3&&it>0) break; g=std::max(n1+e,it>15?g:-1e9); g3=std::max(n3+e,it>15?g3:-1e9); if(it==29){t.ok=false; return;} }
  I cc=hull(C(c0),C(c0)+C(g)*C(h)),kk=hull(C(k0),C(k0)+C(g3)*C(h));
  if(!((C(g)-(w*(SIXTH+kk)-cc*w2s)).a>0&&(C(g3)-(w7*SIXTH-kk*w1n+cc*mx0(-hf))).a>0&&kk.a>=0.16667)){ t.ok=false; return; }   // (F5), (F6), final check
  double m4=(w7*SIXTH-cc*mx0(hf)).a, m3=1e9;                                                  // (F4) times w
  if(Pt.a<=0){ I Ps={Pt.a,std::min(Pt.b,0.)}; I sg=C(2)-w2s*iw; m3=(C(2)-q+Ps*SIXTH+cc*mn0(C(18)*R-Ps*sg)).a; }
  if(!(m4>0&&m3>0)) t.ok=false; else { M4=std::min(M4,m4); M3=std::min(M3,m3); }
  t.c=(C(c0)+C(g)*C(h)).b; t.c3=(C(k0)+C(g3)*C(h)).b; CMX=std::max(CMX,t.c); C3MX=std::max(C3MX,t.c3); }
static int cell(I p,I a,I b,bool win){ Dl one; zero(one); one.v=C(1); Dl x; zero(x); x.v=p; x.d[0]=C(1);
  Dl Wd=poly(Wq,x,one),Vd=poly(Vq,x,one); I pm=C(mid(p)); I W0=poly(Wq,pm,C(1)),V0=poly(Vq,pm,C(1)); double am=mid(a),bm=mid(b);
  I dp=p-pm; I w=W0+Wd.d[0]*dp+b,v=V0+Vd.d[0]*dp+a; I R16=C(16)*inv(C(100));
  D5 J=statemap(p,w,v,R16),c=statemap(pm,W0+C(bm),V0+C(am),R16); array<array<I,n>,n> G; for(int i=0;i<n;i++){ G[i][0]=J[i].d[0]+J[i].d[1]*Wd.d[0]+J[i].d[2]*Vd.d[0]; G[i][1]=J[i].d[1]; G[i][2]=J[i].d[2]; }
  I e[3]={dp,b-C(bm),a-C(am)}; V5 cc; for(int i=0;i<n;i++) cc[i]=c[i].v; Set s=reframe(cc,G,e,3); V5 X=box(s); int r=test(X),ns=0; Tst t{CSTART,C3START};
  while(!r){ if(++ns>600) return OPEN; double h=0.14/(1+0.8*X[4].b); if(win) h*=0.7; if(X[4].a>64) return OPEN; V5 Z; NST++; V5 X0=X; X=step(s,h,nullptr,&Z);
    if(win&&t.ok){ for(int i=0;i<n;i++) Z[i]=hull(Z[i],X0[i]); tests(Z,h,t); }
    r=test(X); if(!r&&win&&t.ok&&t.ph==1&&X[4].a>=1.2&&X[3].b<0){ I iw=inv(X[0]),y=X[2]*iw; I h6=X[3]*iw+C(7)*X[2]+C(4)*X[1]*y-y*y*THIRD-C(12); if(h6.b<0){ RMN=std::min(RMN,X[4].a); RMX=std::max(RMX,X[4].b); return STRIP; } }
    if(!r&&(X[0].b-X[0].a>0.3||X[4].b-X[4].a>0.6*X[4].a)) return OPEN; }
  return r; }
static bool rec(I p,I a,I b,bool win,int depth){ int r=0; try{ r=cell(p,a,b,win);}catch(Bad&){r=0;} if(r){ NC[r]++; return true; } double wp=300*(p.b-p.a),wb=450*(b.b-b.a),wa=150*(a.b-a.a);
  if(depth<=0){ NC[0]++; if(NC[0]<8) printf("  OPEN q [%.6f,%.6f] a %.1e b %.1e\n",p.a,p.b,mid(a),mid(b)); return false; } if(NC[0]>20) return false;
  if(wp>=wb&&wp>=wa){ double m=mid(p); return rec({p.a,m},a,b,win,depth-1)&&rec({m,p.b},a,b,win,depth-1); }
  if(wb>=wa){ double m=mid(b); return rec(p,a,{b.a,m},win,depth-1)&&rec(p,a,{m,b.b},win,depth-1); } double m=mid(a); return rec(p,{a.a,m},b,win,depth-1)&&rec(p,{m,a.b},b,win,depth-1); }
static bool window(double q0,double q1,int N,bool win,int depth,double av,double aw,const char*nm){ bool g=true; double last=q0; for(int i=0;i<N&&g;i++){ I p={last,i==N-1?q1:q0+(q1-q0)*(i+1)/N}; last=p.b; double S=up(up(p.b+0.48000001)),S4=up(S*S*S*S*(1+1e-14)),A=up(av*S4),W=up(aw*S4); g=rec(p,{-A,A},{-W,W},win,depth)&&g; }
  printf("%s: covered q [%.17g,%.17g] %s | down %ld up %ld tested %ld open %ld steps %ld\n",nm,q0,last,g?"all":"NOT all",NC[1],NC[2],NC[4],NC[0],NST); return g&&last==q1; }
int main(int c,char**v){ setbuf(stdout,0); auto arg=[&](int i,double d){return c>i?atof(v[i]):d;}; double qa=arg(1,.6433),qb=arg(2,.6465); int depth=(int)arg(6,18); double av=1e-4,aw=2e-4;
  if(c>7){ CSTART=arg(7,.048); C3START=arg(8,.24); av=arg(9,av); aw=arg(10,aw); }
  bool g=true; int Nl=(int)arg(3,20),Nw=(int)arg(4,4),Nh=(int)arg(5,20); if(Nw) g=window(qa,qb,Nw,true,depth,av,aw,"window")&&g; printf("  tests: min F3 %.4g  F4*w %.4g  max c %.4g c3 %.4g  end r^2 in [%.4f,%.4f], c needed up to r^2 = %.4f\n",M3,M4,CMX,C3MX,RMN,RMX,RC);
  if(Nl) g=window(0.3199999,qa,Nl,false,depth,av,aw,"low")&&g; if(Nh) g=window(qb,1.0000001,Nh,false,depth,av,aw,"high")&&g; bool full=Nl&&Nw&&Nh; printf("RESULT zone2 %s%s\n",g?"PASSED":"FAILED",full?"":" (part)"); return g?0:1; }
