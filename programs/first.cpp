// First program for certificate (C): C++17, no libraries. Interval arithmetic with outward widening, Taylor series with weighted l1 bounds for the tails.
// Compile: c++ -O3 -ffp-contract=off -std=c++17 -o first first.cpp     Run: ./first control ; ./first all 0 278     (VB=1 in the environment prints the attempts for the strips)
// intervals of doubles, outward widening after rounding to nearest: |error| <= 2^-53 |c|; we widen by 2^-51 |c| + 1e-290
#include <cmath>
#include <algorithm>
struct I{ double l,h; I():l(0),h(0){} I(double a):l(a),h(a){} I(double a,double b):l(a),h(b){} };
static inline double dn(double a){ return a-(std::fabs(a)*4.440892098500626e-16+1e-290);} static inline double up(double a){ return a+(std::fabs(a)*4.440892098500626e-16+1e-290);}
static inline I operator+(const I&a,const I&b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(const I&a,const I&b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline I operator-(const I&a){return I(-a.h,-a.l);}
static inline I operator*(const I&a,const I&b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s))));}
static inline I operator/(const I&a,const I&b){ if(!(b.l>0||b.h<0)) return I(-INFINITY,INFINITY); double p=a.l/b.l,q=a.l/b.h,r=a.h/b.l,s=a.h/b.h;return I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s))));}
static inline I cap(const I&a,const I&b){ return I(std::max(a.l,b.l),std::min(a.h,b.h)); }
static inline I hull(const I&a,const I&b){ return I(std::min(a.l,b.l),std::max(a.h,b.h)); }
static inline double mag(const I&a){return std::max(std::fabs(a.l),std::fabs(a.h));}
static inline double mid(const I&a){return 0.5*(a.l+a.h);} static inline double wid(const I&a){return a.h-a.l;}
static inline bool ok(const I&a){return std::isfinite(a.l)&&std::isfinite(a.h)&&a.l<=a.h;}
template<class S,int M> struct Dual{ S v,e[M];
 Dual(){} Dual(double a):v(a){for(int i=0;i<M;i++)e[i]=S(0.0);} };
#define DT Dual<S,M>
#define TP template<class S,int M> inline
TP DT operator+(const DT&a,const DT&b){DT c;c.v=a.v+b.v;for(int i=0;i<M;i++)c.e[i]=a.e[i]+b.e[i];return c;}
TP DT operator-(const DT&a,const DT&b){DT c;c.v=a.v-b.v;for(int i=0;i<M;i++)c.e[i]=a.e[i]-b.e[i];return c;}
TP DT operator-(const DT&a){DT c;c.v=-a.v;for(int i=0;i<M;i++)c.e[i]=-a.e[i];return c;}
TP DT operator*(const DT&a,const DT&b){DT c;c.v=a.v*b.v;for(int i=0;i<M;i++)c.e[i]=a.v*b.e[i]+a.e[i]*b.v;return c;}
TP DT operator/(const DT&a,const DT&b){DT c;c.v=a.v/b.v;for(int i=0;i<M;i++)c.e[i]=(a.e[i]-c.v*b.e[i])/b.v;return c;}
// the scaled system: unknowns r(=x),s,X,X1,b,g,w; parameters lam, eta. T: Dual<I,M> (real) or Dual<Bl,M> (complex disc)
template<class T> struct St{ T v[7]; };
template<class T> struct Par{ T lam,eta,del; };
#ifndef ORD
#define ORD 24
#endif
template<class T> struct Jet{ T a[7][ORD+1]; };
template<class T> static inline T conv(const T*a,const T*b,int k){ T c=a[0]*b[k]; for(int i=1;i<=k;i++) c=c+a[i]*b[k-i]; return c; }
template<class T> void jet(const St<T>&y,const Par<T>&P,Jet<T>&J,bool hor,int n=ORD){
  static thread_local T sr[ORD+2],r2[ORD+2],sr2[ORD+2],f[ORD+2],xi[ORD+2],c[ORD+2],srb[ORD+2],sg[ORD+2],m1[ORD+2],m2[ORD+2],xg[ORD+2];
  T *r=J.a[0],*s=J.a[1],*X=J.a[2],*X1=J.a[3],*b=J.a[4],*g=J.a[5],*w=J.a[6];
  for(int i=0;i<7;i++) J.a[i][0]=y.v[i];
  for(int k=0;k<=n;k++){
    sr[k]=conv(s,r,k); r2[k]=conv(r,r,k); sr2[k]=conv(sr,sr,k); srb[k]=conv(sr,b,k);
    if(hor){ T a=w[k]-T(12.0)*srb[k]; c[k]=T(0.0);
      for(int j=1;j<=k;j++){ a=a-T(2.0)*X1[j]*g[k-j]; c[k]=c[k]+X[j]*g[k-j]; }
      T e=T(0.0); for(int i=0;i<=k;i++) e=e+sr[i]*c[k-i]; a=a+T(2.0)*e;
      for(int i=2;i<=k;i++) a=a-X[i]*T(double(k-i+1))*g[k-i+1];
      T gg=a/T(double(k+2)); if(k>0) g[k]=gg; f[k]=T(0.0); for(int i=1;i<=k;i++) f[k]=f[k]+X[i]*sr2[k-i];
    } else { c[k]=conv(X,g,k); f[k]=conv(sr2,X,k); }
    if(k==n) break;
    xi[k]=-f[k]-P.del*b[k]; if(k==0) xi[k]=xi[k]+P.lam;
    xg[k]=conv(X1,g,k); T dk(double(k+1));
    r[k+1]=conv(r,sr,k)/dk;
    T a=P.del*g[k]/T(6.0); for(int i=1;i<=k;i++) a=a-r[i]*sg[k-i]; sg[k]=a/r[0]; s[k+1]=sg[k]/dk;
    X[k+1]=X1[k]/dk;
    a=-(P.del*c[k])-T(6.0)*xi[k]; if(k==0) a=a+T(2.0)*P.lam; X1[k+1]=a/dk;
    b[k+1]=(-(T(2.0)*srb[k])-xg[k]/T(6.0))/dk;
    m1[k]=P.eta*r2[k]+xi[k]+conv(sr,X1,k); m2[k]=T(12.0)*b[k]-T(2.0)*c[k];
    w[k+1]=(conv(g,m1,k)+conv(sr2,m2,k))/dk;
    if(!hor){ T e=w[k]-T(2.0)*xg[k]+T(2.0)*conv(sr,c,k)-T(12.0)*srb[k];
      for(int i=1;i<=k;i++) e=e-X[i]*T(double(k+1-i))*g[k+1-i];
      g[k+1]=e/(dk*X[0]); }
  }
}
// right hand side; for hor the last-but-one entry returns the bracket G=w+2srXg-12srb used in g = int X G / X^2
template<class T> void rhs(const St<T>&y,const Par<T>&P,St<T>&F,bool hor){ const T&r=y.v[0],&s=y.v[1],&X=y.v[2],&X1=y.v[3],&b=y.v[4],&g=y.v[5],&w=y.v[6];
  T sr=s*r,c=X*g,sr2=sr*sr,xi=P.lam-sr2*X-P.del*b;
  F.v[0]=r*sr; F.v[1]=P.del*g/(T(6.0)*r); F.v[2]=X1; F.v[3]=T(2.0)*P.lam-P.del*c-T(6.0)*xi; F.v[4]=-(T(2.0)*(sr*b))-X1*g/T(6.0);
  T G=w+T(2.0)*(sr*c)-T(12.0)*(sr*b); F.v[5]=hor?G:(G-T(2.0)*(X1*g))/X; F.v[6]=g*(P.eta*(r*r)+xi+sr*X1)+sr2*(T(12.0)*b-T(2.0)*c); }
#define M 2
typedef Dual<I,M> DI; typedef St<DI> SI;
static inline I&comp(DI&a,int j){ return j==0?a.v:a.e[j-1]; }
// rigorous bounds for the tails of the Taylor series: weighted l1 norms sum |a_k| rho^k (a Banach algebra). All numbers nonnegative doubles;
// every finished quantity is multiplied by 1+1e-11, which dominates the rounding of fewer than 1000 operations with nonnegative numbers.
struct ND{ double v,e[M]; };
static const double UPF=1+1e-11;
struct NS{ ND m[ORD+1]; ND t; };           // m[k] >= |a_k| rho^k for the orders that are listed, t >= sum over everything else (orders >= ORD only)
static inline ND nadd(const ND&a,const ND&b){ ND c; c.v=a.v+b.v; for(int j=0;j<M;j++) c.e[j]=a.e[j]+b.e[j]; return c; }
static inline ND nscl(const ND&a,double s){ ND c; c.v=a.v*s*UPF; for(int j=0;j<M;j++) c.e[j]=a.e[j]*s*UPF; return c; }
static inline ND nzero(){ ND c; c.v=0; for(int j=0;j<M;j++) c.e[j]=0; return c; }
static inline void nfma(ND&c,const ND&a,const ND&b){ c.v+=a.v*b.v; for(int j=0;j<M;j++) c.e[j]+=a.v*b.e[j]+a.e[j]*b.v; }
static NS operator+(const NS&a,const NS&b){ NS c; for(int k=0;k<=ORD;k++) c.m[k]=nscl(nadd(a.m[k],b.m[k]),1); c.t=nscl(nadd(a.t,b.t),1); return c; }
static NS operator*(const NS&a,const NS&b){ NS c; ND A=a.t,Bn=b.t; ND sb=nzero(); // sb = norm of b.m
  for(int k=0;k<=ORD;k++){ ND s=nzero(); for(int i=0;i<=k;i++) nfma(s,a.m[i],b.m[k-i]); c.m[k]=nscl(s,1); sb=nadd(sb,b.m[k]); }
  ND t=nzero(); ND suf=nzero(); // products of listed orders with sum > ORD
  for(int i=1;i<=ORD;i++){ suf=nadd(suf,b.m[ORD+1-i]); nfma(t,a.m[i],suf); }
  ND sa=nzero(); for(int k=0;k<=ORD;k++) sa=nadd(sa,a.m[k]);
  nfma(t,A,sb); nfma(t,sa,Bn); nfma(t,A,Bn); c.t=nscl(t,1+1e-12); return c; }
static NS cst(const DI&a){ NS c; for(int k=0;k<=ORD;k++) c.m[k]=nzero(); c.m[0].v=mag(a.v); for(int j=0;j<M;j++) c.m[0].e[j]=mag(a.e[j]); c.t=nzero(); return c; }
static NS smul(double s,const NS&a){ NS c; for(int k=0;k<=ORD;k++) c.m[k]=nscl(a.m[k],s); c.t=nscl(a.t,s); return c; }
static NS shift(const NS&a,double rho){ NS c; c.m[0]=nzero(); for(int k=0;k<ORD;k++) c.m[k+1]=nscl(a.m[k],rho); c.t=nscl(nadd(a.t,a.m[ORD]),rho); return c; } // z*a ; order ORD of a goes to the rest
static NS poly(const DI*a,double rho,int last){ NS c; double p=1; for(int k=0;k<=ORD;k++){ if(k<=last){ c.m[k].v=mag(a[k].v)*p*UPF; for(int j=0;j<M;j++) c.m[k].e[j]=mag(a[k].e[j])*p*UPF; } else c.m[k]=nzero(); p*=rho*UPF; } c.t=nzero(); return c; }
static inline ND top(const NS&a){ return nscl(nadd(a.m[ORD],a.t),1); } // everything of order >= ORD
static inline ND top1(const NS&a){ return nscl(nadd(a.m[ORD-1],nadd(a.m[ORD],a.t)),1); } // everything of order >= ORD-1: needed for a_{k+1} = F_k/(k+1), k+1 >= ORD
static inline bool nle(const ND&a,const ND&b){ if(!(a.v<=b.v)) return false; for(int j=0;j<M;j++) if(!(a.e[j]<=b.e[j])) return false; return true; }
static inline bool nfin(const ND&a){ bool f=std::isfinite(a.v); for(int j=0;j<M;j++) f=f&&std::isfinite(a.e[j]); return f; }
// tails: del[i] >= sum_{k>=ORD} |a_k| rho^k for the seven unknowns
static bool tails(const Jet<DI>&J,const Par<DI>&P,double rho,bool hor,double del[7][M+1]){
  static thread_local DI u[ORD+1],Y[ORD+1],xh[ORD+1],mm[ORD+1],t1[ORD+1]; const DI*r=J.a[0],*s=J.a[1],*X=J.a[2],*X1=J.a[3],*b=J.a[4],*g=J.a[5],*w=J.a[6];
  auto invs=[&](const DI*a,DI*o,int n){ o[0]=DI(1.0)/a[0]; for(int k=1;k<=n;k++){ DI c=a[1]*o[k-1]; for(int i=2;i<=k;i++) c=c+a[i]*o[k-i]; o[k]=-(c/a[0]); } };
  invs(r,u,ORD); int L=ORD-1; // unknowns are listed up to order L = ORD-1; orders >= ORD are in t
  if(!hor) invs(X,Y,ORD); else { for(int k=0;k<ORD;k++) xh[k]=X[k+1]; xh[ORD]=DI(0.0); invs(xh,Y,L); for(int k=0;k<=L;k++) t1[k]=conv(xh,xh,k); for(int k=0;k<=L;k++) mm[k]=conv(t1,g,k); }
  NS nr=poly(r,rho,L),nu=poly(u,rho,L),ns=poly(s,rho,L),nX1=poly(X1,rho,L),nb=poly(b,rho,L),ng=poly(g,rho,L),nw=poly(w,rho,L),nX=poly(X,rho,L),nY=poly(Y,rho,L),nxh,nm; if(hor){ nxh=poly(xh,rho,L); nm=poly(mm,rho,L); }
  NS lam=cst(P.lam),eta=cst(P.eta),dl=cst(P.del); NS*un[9]={&nr,&nu,&ns,&nX1,&nb,&nw,hor?&nxh:&nX,hor?&nm:&ng,&nY};
  // first guess: order ORD of the jets
  double p=1; for(int k=0;k<ORD;k++) p*=rho; { const DI*q[7]={r,u,s,X1,b,w,X}; for(int i=0;i<7;i++){ un[i]->t.v=2*mag(q[i][ORD].v)*p+1e-14; for(int j=0;j<M;j++) un[i]->t.e[j]=2*mag(q[i][ORD].e[j])*p+1e-14; } for(int i=6;i<9;i++){ ND z=nscl(un[i]->m[L],1); un[i]->t.v=z.v+1e-14; for(int j=0;j<M;j++) un[i]->t.e[j]=z.e[j]+1e-14; } }
  double q=rho/ORD*UPF;
  for(int it=0;it<9;it++){
    if(hor){ NS y2=nY*nY; NS gg=y2*nm; ng.t=top(gg); nX=shift(nxh,rho); }
    NS sr=ns*nr,sr2=sr*sr,c=nX*ng,xi=lam+sr2*nX+dl*nb,x1g=nX1*ng,srb=sr*nb;
    ND nt[9]; nt[0]=nscl(top1(nr*sr),q); nt[1]=nscl(top1(ns),q); nt[2]=nscl(top1(dl*ng*nu),q/6); nt[3]=nscl(top1(dl*c+smul(6,xi)),q);
    nt[4]=nscl(top1(smul(2,srb)+smul(1.0/6*UPF,x1g)),q); nt[5]=nscl(top1(ng*(eta*(nr*nr)+xi+sr*nX1)+sr2*(smul(12,nb)+smul(2,c))),q);
    NS G=nw+smul(2,sr*c)+smul(12,srb);
    if(hor){ nt[6]=nscl(top(nX1),1.0/(ORD+1)); nt[7]=nscl(top(nxh*G),1.0/(ORD+2)); nt[8]=nscl(top(nX1*(nY*nY)),1.0/(ORD+1)); }
    else { nt[6]=nscl(top1(nX1),q); nt[7]=nscl(top1(nY*(G+smul(2,x1g))),q); nt[8]=nscl(top1(nX1*(nY*nY)),q); }
    bool in=true; for(int i=0;i<9;i++){ if(!nfin(nt[i])||nt[i].v>1e6) return false; if(!nle(nt[i],un[i]->t)) in=false; }
    if(in){ if(hor){ nX=shift(nxh,rho); } ND o[7]={un[0]->t,un[2]->t,hor?top(nX):un[6]->t,un[3]->t,un[4]->t,ng.t,un[5]->t}; for(int i=0;i<7;i++){ del[i][0]=o[i].v; for(int j=0;j<M;j++) del[i][j+1]=o[i].e[j]; } return true; }
    for(int i=0;i<9;i++){ un[i]->t=nscl(nt[i],it<2?1.3:1.6); un[i]->t.v+=1e-15; for(int j=0;j<M;j++) un[i]->t.e[j]+=1e-15; } }
  return false; }
static inline I powi(double th,int n){ I c(1.0); for(int i=0;i<n;i++) c=c*I(th); return c; }
// value at z in [0,theta*rho] (z interval): Taylor sum + remainder
static SI taylor(const Jet<DI>&J,const I&z,double rho,double del[7][M+1],int n){ double th=up(z.h/rho); I rem=powi(th,n)/(I(1.0)-I(th)); SI y;
  for(int i=0;i<7;i++) for(int j=0;j<=M;j++){ I c=j==0?J.a[i][n-1].v:J.a[i][n-1].e[j-1]; for(int k=n-2;k>=0;k--){ const DI&a=J.a[i][k]; c=c*z+(j==0?a.v:a.e[j-1]); } double e=up(rem.h*del[i][j]); comp(y.v[i],j)=c+I(-e,e); }
  return y; }
struct Obs{ DI x,f,B,b,c,N,q,p,PP; };
static Obs obs(const SI&y,const Par<DI>&P){ Obs o; DI sr=y.v[1]*y.v[0]; o.x=y.v[0]; o.f=sr*sr*y.v[2]; o.b=y.v[4]; o.B=P.del*o.b; o.c=y.v[2]*y.v[5]; DI xi=P.lam-o.f-o.B; o.N=-(sr*y.v[3]); o.q=P.del*o.c+DI(6.0)*xi; DI t=DI(6.0)*(sr*xi); o.p=P.del*y.v[6]-t; o.PP=DI(6.0)*(P.eta*(y.v[0]*y.v[0]*sr))-o.p; return o; }
static inline void mv(DI&a,const DI&c,const double*D){ I s=c.v; for(int j=0;j<M;j++) s=s+a.e[j]*I(-D[j],D[j]); I t=cap(a.v,s); if(t.l<=t.h) a.v=t; }
static void mvo(Obs&o,const Obs&c,const double*D){ mv(o.x,c.x,D);mv(o.f,c.f,D);mv(o.B,c.B,D);mv(o.b,c.b,D);mv(o.c,c.c,D);mv(o.N,c.N,D);mv(o.q,c.q,D);mv(o.p,c.p,D);mv(o.PP,c.PP,D); }
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
// chart 1: parameters u0 = rho = 1/r_h^2, u1 = eta = r_h^2/kappa; lam = rho*eta
// sheared: eta = SH0 + SH1*(rho-SHc) + u1
static double SH0=0,SH1=0,SHc=0;
static void init(I u0,I u1,Par<DI>&P,SI&y){ DI a,b; a.v=u0;a.e[0]=I(1.0);a.e[1]=I(0.0); b.v=I(SH0)+I(SH1)*(u0-I(SHc))+u1;b.e[0]=I(SH1);b.e[1]=I(1.0); P.lam=a*b;P.eta=b;P.del=DI(1.0)-P.lam;
  y.v[0]=DI(1.0);y.v[1]=DI(1.0);y.v[2]=DI(0.0);y.v[3]=DI(1.0);y.v[4]=DI(-1.0);y.v[5]=DI(3.0)*b;y.v[6]=DI(6.0)*b-DI(12.0); }
static double RF=0.95,TH=0.5; static int NSUB=4;
struct Run; static char endset(const Run&R);
struct Run{ Par<DI> P,PC; SI y,yc; double D[M]; I rhoI; double rho; bool hor; int steps; Obs o,oc; Jet<DI> J,JC; double del[7][M+1],delc[7][M+1]; double z;
  Run(I a,I b){ rhoI=a; init(a,b,P,y); double ca=mid(a),cb=mid(b); init(I(ca),I(cb),PC,yc); D[0]=up(std::max(a.h-ca,ca-a.l)); D[1]=up(std::max(b.h-cb,cb-b.l)); rho=0.12; hor=true; steps=0; z=0; }
  static double guess(const Jet<DI>&J){ double q=0; for(int i=0;i<7;i++){ double a0=0; for(int k=0;k<4;k++) a0=std::max(a0,mag(J.a[i][k].v)); a0=std::max(a0,1e-2); for(int k=ORD-4;k<=ORD-1;k++) q=std::max(q,pow(mag(J.a[i][k].v)/a0,1.0/k)); } return 1/std::max(q,1e-6); }
  bool prepare(){ jet(y,P,J,hor); jet(yc,PC,JC,hor); double r=RF*guess(JC); for(int t=0;t<18;t++,r*=0.85){ if(tails(J,P,r,hor,del)&&tails(JC,PC,r,hor,delc)){ rho=r; return true; } } return false; }
  void eval(const I&h,SI&Y,SI&C){ Y=taylor(J,h,rho,del,ORD); C=taylor(JC,h,rho,delc,ORD); }
  char sub=0; bool step(){ double th=TH; sub=0; if(!prepare()) return false; double h=th*rho; SI Y,C; for(int q=1;q<NSUB&&!hor;q++){ eval(I(h*q/NSUB),Y,C); for(int i=0;i<7;i++) mv(Y.v[i],C.v[i],D); o=obs(Y,P); oc=obs(C,PC); mvo(o,oc,D); SI ys=y; y=Y; sub=endset(*this); y=ys; if(sub) return true; } eval(I(h),Y,C); for(int i=0;i<7;i++) mv(Y.v[i],C.v[i],D); y=Y;yc=C; hor=false; z+=h; steps++; o=obs(y,P); oc=obs(yc,PC); mvo(o,oc,D); return ok(o.f.v)&&ok(o.b.v)&&ok(o.c.v)&&ok(o.N.v)&&ok(y.v[1].v)&&wid(o.x.v)<0.5; }
};
inline I sq(const I&a){ double l=std::fabs(a.l),h=std::fabs(a.h); if(l>h) std::swap(l,h); if(a.l<=0&&a.h>=0) l=0; return I(dn(l*l),up(h*h)); }
// end sets. returns 'E','T' or 0
static char endset(const Run&R){ const Obs&o=R.o; I X1=R.y.v[3].v,s=R.y.v[1].v;
  // end set P: s>0, Q>0, p>=0, q>=4 (units: q = kappa*qhat, so qhat >= 4 lam)
  { I Qh=R.P.del.v*o.c.v; if(s.l>0&&Qh.l>0&&o.p.v.l>=0&&o.q.v.l>=up(4*R.P.lam.v.h)) return 'P'; }
  if(X1.l>0&&o.q.v.h<0&&o.p.v.h<0&&o.PP.v.l>0) return 'E';

  I r2=R.P.eta.v*sq(o.x.v), lamI=R.P.lam.v, rho=R.rhoI; double lam=lamI.h,f=o.f.v.h,B=mag(o.B.v); // r2 = r^2/kappa (hats), so r^2>=a means r2>=a*lam
  auto ge=[&](double num,double den){ return (I(den)*r2-I(num)*lamI).l>=0; }; // r^2 >= num/den
  bool gt4f=(r2-I(4.0)*o.f.v).l>0;
  if(o.b.v.h<0&&o.c.v.l>0){ // set Y: b<0<c, y = c + w/(s x) >= 0
    I y=o.c.v+R.y.v[6].v/(s*o.x.v); if(!(s.l>0&&y.l>=0&&(rho.h<3||o.PP.v.l>0))) return 0; bool up1=ge(2,3), dn1=(o.q.v.l>=0||o.p.v.h<0)&&((rho.h<=1.125)||(ge(2,1)&&gt4f&&o.f.v.h<=lamI.l));
    if((R.P.del.v.l>=0||dn1)&&(R.P.del.v.h<=0||up1)) return 'Y'; return 0; }
  if(!(s.l>0&&o.N.v.l>0)) return 0;
  if(o.b.v.l>0&&o.c.v.l>0){} else if(o.b.v.h<0&&o.c.v.h<0){} else return 0;
  bool four=(o.b.v.l>0?o.c.v.l>=up(4*o.b.v.h):o.c.v.h<=dn(4*o.b.v.l)); // Q >= 4B if B > 0
  bool pos=R.P.del.v.h>0&&o.b.v.l>0||R.P.del.v.l<0&&o.b.v.h<0, neg=R.P.del.v.h>0&&o.b.v.h<0||R.P.del.v.l<0&&o.b.v.l>0;
  bool tp=ge(2,3)&&(four||(B<=lamI.l&&gt4f&&ge(16,9)));                                  // T+
  bool tm=(o.q.v.l>=0||o.p.v.h<0)&&gt4f&&ge(2,1)&&r2.l>=up(up(f+lam)+B);              // T-
  if((!pos||tp)&&(!neg||tm)) return 'T'; return 0; }

static long NST=0;
// strip test at x = x1: returns 1 if the cone lemma applies on this box
static DI ddx(const DI&o,const I&oz,const DI&x,const I&xz){ DI r=o; for(int j=0;j<M;j++) r.e[j]=o.e[j]-oz/xz*x.e[j]; return r; }
static double LP=0; // sup of l' in the last strip test
static bool cone(double b1,double m1,double mu1,double kk,double jj){ // b1=sup|B/f|, m1=sup 1/f, mu1=inf r^2/f at r1; kk>=|g'|/l', jj>=|beta'|/l'
  double K=4,nm=0,m0=0,mu0=0; for(int t=0;t<30;t++){ m0=std::max(1.0,m1)*exp(K*b1)*(1+1e-12); nm=3-m0-b1; if(nm<=2*b1+0.05) return false; double Kn=std::max(1/(1-b1),2/(nm-2*b1))*(1+1e-12); if(Kn<=K&&t>5) break; K=std::max(Kn,t<5?0:K)*(1+1e-9); if(t==29) return false; }
  m0=std::max(1.0,m1)*exp(K*b1)*(1+1e-12); nm=3-m0-b1; mu0=mu1*exp(-K*b1)*(1-1e-12); if(mu0<4*(1+b1)*1.0000001||mu1/m1<4*(1+b1)*1.0000001) return false;
  { double In=6/(mu0-1); if(!(3-exp(In/3)*(1+b1+In/2)>1e-6)) return false; } // exit Q=0>B with q<0<=p
  double c=sqrt(mu0-4), cg=m0*std::max(1.0,(2/nm)*(1+(m0+2*b1)/nm)), cb=std::max(1.0,4/nm+2*m0/nm/nm+4*b1/nm/nm);
  for(double k=0.02;k<0.9;k+=0.02) for(double j=0.01;j<0.6;j+=0.01){ if(k<kk||j<jj) continue;
    double a1=1-k*(mu0/(mu0-4)+m0/nm)-j/nm, a2=1-3*b1/nm/nm-k*(m0/nm+3*m0*b1/nm/nm/nm)-j*((m0+b1)/nm/nm+3*b1/nm/nm/nm), a0=k*cg+j*cb;
    auto pos=[&](double A,double B,double C){ return A>1e-6&&B>1e-6&&2*sqrt(A*B)*c>C+1e-6; };
    if(!pos(a1,a2,a0)) continue; if(!pos(k*a1,k*a2-(2/nm)*(j+b1),j+k*a0)) continue;
    if(!pos(j*a1,j*(1-3*b1/nm)+j*a2-b1*(1+2*b1/nm)-b1*m0*k/nm,j*a0+b1*m0*k-j*(1-2*b1))) continue; return true; }
  return false; }
// constants of Lemma C for a piece of the strip; add() makes them common to several pieces (Lemma C needs ONE set for the whole strip)
struct SC{ double b1=0,m1=0,mu1=1e300,kk=0,jj=0; void add(const SC&o){ b1=std::max(b1,o.b1); m1=std::max(m1,o.m1); mu1=std::min(mu1,o.mu1); kk=std::max(kk,o.kk); jj=std::max(jj,o.jj); } };
static bool cone(const SC&c){ return cone(c.b1,c.m1,c.mu1,c.kk,c.jj); }
static SC LAST;
static bool strip(I a,I b,double x1,bool pr=false){ Run R(a,b); const DI&E=R.P.eta;
  for(int n=0;n<200;n++){ NST++; if(!R.prepare()) return false; double h=TH*R.rho; SI Y,C; bool cross=false;
    for(int t=0;t<60;t++){ R.eval(I(h),Y,C); for(int i=0;i<7;i++) mv(Y.v[i],C.v[i],R.D); I x=Y.v[0].v; if(!ok(x)) return false; if(x.h<x1) break; if(x.l>x1){ cross=true; break; } h*=0.93; if(t==59) return false; }
    if(!cross){ R.y=Y;R.yc=C;R.hor=false; if(!(wid(Y.v[0].v)<0.5)) return false; continue; }
    double za=0,zb=h; for(int t=0;t<40;t++){ double zz=0.5*(za+zb); SI A,Cc; R.eval(I(zz),A,Cc); mv(A.v[0],Cc.v[0],R.D); if(A.v[0].v.h<x1) za=zz; else break; } 
    for(int t=0;t<40;t++){ double zz=0.5*(za+zb); SI A,Cc; R.eval(I(zz),A,Cc); mv(A.v[0],Cc.v[0],R.D); if(A.v[0].v.l>x1) zb=zz; else break; }
    // sharpen za towards x1
    { double lo=za,hi=zb; for(int t=0;t<40;t++){ double zz=0.5*(lo+hi); SI A,Cc; R.eval(I(zz),A,Cc); mv(A.v[0],Cc.v[0],R.D); if(A.v[0].v.h<x1) lo=zz; else hi=zz; } za=lo; }
    { double lo=za,hi=zb; for(int t=0;t<40;t++){ double zz=0.5*(lo+hi); SI A,Cc; R.eval(I(zz),A,Cc); mv(A.v[0],Cc.v[0],R.D); if(A.v[0].v.l>x1) hi=zz; else lo=zz; } zb=hi; }
    I zi(za,zb); R.eval(zi,Y,C); for(int i=0;i<7;i++) mv(Y.v[i],C.v[i],R.D); Obs o=obs(Y,R.P),oc=obs(C,R.PC); mvo(o,oc,R.D);
    I x=Y.v[0].v,s=Y.v[1].v,X=Y.v[2].v,X1=Y.v[3].v,bb=o.b.v,g=Y.v[5].v,w=Y.v[6].v,cc=o.c.v,sx=s*x; if(!(s.l>0&&bb.h<0&&cc.l>0&&o.N.v.l>0&&o.f.v.l>0)) return false;
    I xz=x*sx, xi=R.P.lam.v-o.f.v-o.B.v, Qh=R.P.del.v*cc, fz=sx*(xi+Qh/I(3.0)), bz=-(I(2.0)*(sx*bb))-X1*g/I(6.0), cz=w+I(2.0)*(sx*cc)-I(12.0)*(sx*bb)-X1*g;
    I xe=Y.v[0].e[1]; I fe=o.f.e[1]-fz/xz*xe, be=o.b.e[1]-bz/xz*xe, ce=o.c.e[1]-cz/xz*xe, Be=o.B.e[1]-R.P.del.v*bz/xz*xe; (void)X;
    I le=ce/cc-be/bb, ge=fe/o.f.v-I(1.0)/E.v, bt=o.B.v/o.f.v, bte=Be/o.f.v-bt*(fe/o.f.v), m=R.P.lam.v/o.f.v, mu=E.v*I(dn(x1*x1),up(x1*x1))/o.f.v;
    if(pr) printf("x1 %.2f steps %d l' [%.3g,%.3g] g' [%.3g,%.3g] beta' [%.3g,%.3g] beta [%.4f,%.4f] m [%.3f,%.3f] mu [%.3f,%.3f] nu [%.3f,%.3f] n %.3f\n",x1,n,le.l,le.h,ge.l,ge.h,bte.l,bte.h,bt.l,bt.h,m.l,m.h,mu.l,mu.h,(-cc/bb).l,(-cc/bb).h,mid(o.N.v/o.f.v));
    LP=le.h; if(!(le.l>0)) return false;
    if(R.P.del.v.l<0&&!(o.q.v.l>=0||o.p.v.h<0)) return false;      // hypothesis of Lemma C for d < 0
    LAST.b1=mag(bt); LAST.m1=m.h; LAST.mu1=mu.l; LAST.kk=up(mag(ge)/le.l); LAST.jj=up(mag(bte)/le.l); return cone(LAST); }
  return false; }
// 'E','T' or 0 ; dim = which side to split
static char decide(I a,I b,int&dim,int maxn=140){ Run R(a,b); dim=1; for(int n=0;n<maxn;n++){ NST++; if(!R.step()) break; char e=R.sub?R.sub:endset(R); if(e) return e; const Obs&o=R.o; double s0=R.D[0]*(mag(o.c.e[0])+mag(o.b.e[0])+mag(o.N.e[0])),s1=R.D[1]*(mag(o.c.e[1])+mag(o.b.e[1])+mag(o.N.e[1])); dim=s0>s1?0:1; if(wid(o.c.v)>1.5*(0.3+std::fabs(mid(o.c.v)))&&wid(o.b.v)>1.5*(0.3+std::fabs(mid(o.b.v)))) break; } return 0; }
struct Cnt{ long box=0,fail=0,cE=0,cT=0,cP=0; double min0=1e9,min1=1e9; };
static long TOT=0;
static bool cover(I a,I b,int depth,Cnt&C){ int dim; C.box++; char e=decide(a,b,dim); if(e){ if(e=='E'||e=='G')C.cE++; else if(e=='P'||e=='Y')C.cP++; else C.cT++; C.min0=std::min(C.min0,wid(a)); C.min1=std::min(C.min1,wid(b)); return true; } if(depth==0){ C.fail++; if(C.fail<2) printf("  UNDECIDED rho [%.6f,%.6f] eta [%.6f,%.6f]\n",a.l,a.h,b.l,b.h); return false; }
  if(dim==0){ double m=mid(a); if(!cover(I(a.l,m),b,depth-1,C)) return false; return cover(I(m,a.h),b,depth-1,C); } double m=mid(b); if(!cover(a,I(b.l,m),depth-1,C)) return false; return cover(a,I(m,b.h),depth-1,C); }
static bool coverS(I a,I b,double x1,int depth,int force,Cnt&C,SC&S){ // force: this many halvings in each direction are made in any case
  if(force>0){ double m=mid(a),n=mid(b); return coverS(I(a.l,m),I(b.l,n),x1,depth,force-1,C,S)&&coverS(I(a.l,m),I(n,b.h),x1,depth,force-1,C,S)&&coverS(I(m,a.h),I(b.l,n),x1,depth,force-1,C,S)&&coverS(I(m,a.h),I(n,b.h),x1,depth,force-1,C,S); }
  C.box++; if(strip(a,b,x1)){ S.add(LAST); C.min0=std::min(C.min0,wid(a)); C.min1=std::min(C.min1,wid(b)); return true; } if(depth==0){ C.fail++; return false; }
  if(wid(a)*0.6>wid(b)){ double m=mid(a); return coverS(I(a.l,m),b,x1,depth-1,0,C,S)&&coverS(I(m,a.h),b,x1,depth-1,0,C,S); } double m=mid(b); return coverS(a,I(b.l,m),x1,depth-1,0,C,S)&&coverS(a,I(m,b.h),x1,depth-1,0,C,S); }
static double etastar(double rho){ SH0=SH1=SHc=0; double lo=0.5,hi=1.6; // below: 'neg' (c/b>0 with b... ) decided by sign of b at the end set
  auto sgn=[&](double e){ Run R{I(rho),I(e)}; for(int n=0;n<160;n++){ if(!R.step()) return 0; char k=R.sub?R.sub:endset(R); if(k=='E'||k=='G') return -1; if(k=='P'||k=='Y') return 1; if(k=='T') return R.o.c.v.l>0?1:-1; } return 0; };
  for(int t=0;t<26;t++){ double m=0.5*(lo+hi); int s=sgn(m); if(s==0) break; if(s<0) lo=m; else hi=m; } return 0.5*(lo+hi); }

static const double RHO1=0.2679492; // slightly above 2-sqrt(3)
static const double ETAMAX=2*(1+1e-9); // every black hole has eta < 2 (Theorem 1)
static int ONEFAIL=0; // cells in which every piece passed alone but not with common constants, for some (x1, w)
// one cell; splits itself if necessary. The printed line contains everything that the second program needs, and the common constants of Lemma C.
static bool cell(double r0,double r1,int lev,long&nb){ double rc=0.5*(r0+r1),h=0.25*(r1-r0),hw=0.5*(r1-r0)*(1+1e-12); double e=etastar(rc),ep=etastar(rc+h),eq=etastar(rc-h),sl=(ep-eq)/(2*h);
  SH0=e;SH1=sl;SHc=rc; I A(r0,r1); double w=0,x1=0; bool ok1=false; long nst=0; SC S1; int alone=0;
  for(double x:{2.25,2.5,2.75,3.0,3.25,3.5,3.75,4.0,4.5,5.0,5.5,6.0,7.0,8.0}){ LP=0; if(!strip(I(rc),I(0.0),x)) continue; double w0=0.35/LP;
    for(int t=0;t<4&&!ok1;t++){ if(t==2) w0*=0.4; int force=(t%2)?2:0; Cnt C; SC S; bool cs=coverS(A,I(-w0,w0),x,9,force,C,S),cc=cs&&cone(S); nb+=C.box; if(cs&&!cc) alone++;
      if(getenv("VB")) printf("  x1 %.2f w %.4g pieces %ld: each alone %d, one set of constants %d (b1 %.4f m1 %.4f mu1 %.3f k %.4f j %.4f)\n",x,w0,C.box,cs,cc,S.b1,S.m1,S.mu1,S.kk,S.jj);
      if(cc){ ok1=true; w=w0; x1=x; nst=C.box; S1=S; } } if(ok1) break; }
  ONEFAIL+=alone>0;
  if(ok1){ double low=e+std::fabs(sl)*hw*1.0000001+1e-12,top=ETAMAX-e+std::fabs(sl)*hw*1.0000001+1e-12; Cnt B; bool g=true; double a=w; while(g&&a<low){ double b=std::min(a*2,low); g=cover(A,I(-b,-a),16,B); a=b; } a=w; while(g&&a<top){ double b=std::min(a*2,top); g=cover(A,I(a,b),16,B); a=b; } nb+=B.box;
    if(g){ printf("CELL %.17g %.17g e %.17g s %.17g w %.17g x1 %.4g etamax %.10g b1 %.6g m1 %.6g mu1 %.6g k %.6g j %.6g strip %ld outside %ld E %ld T %ld PY %ld OK\n",r0,r1,e,sl,w,x1,ETAMAX,S1.b1,S1.m1,S1.mu1,S1.kk,S1.jj,nst,B.box,B.cE,B.cT,B.cP); return true; }
    if(lev<4) printf("  cell %.6f %.6f: outside of the strip not decided, halved\n",r0,r1); }
  else if(lev<4) printf("  cell %.6f %.6f: strip fails (every piece alone passed in %d attempts), halved\n",r0,r1,alone);
  if(lev>=4){ printf("OPEN %.17g %.17g strip %s\n",r0,r1,ok1?"passed, outside open":(alone?"passes only piece by piece, not with one set of constants":"fails")); return false; }
  bool p=cell(r0,rc,lev+1,nb); return cell(rc,r1,lev+1,nb)&&p; }
int main(int c,char**v){ if(c<2){ printf("RESULT no command: control | all first last\n"); return 2; }
 if(getenv("TH"))TH=atof(getenv("TH")); if(getenv("NSUB"))NSUB=atoi(getenv("NSUB"));
 if(!strcmp(v[1],"control")){ // wrong statements that must be rejected, and right ones that must pass (rho = 1, r_h = 1: the hole has kappa = 1.36330187862793)
   int bad=0,num=0; auto say=[&](const char*t,bool got,bool want){ printf("%-105s %s\n",t,got==want?"as it must be":"WRONG"); bad+=got!=want; num++; }; Cnt C; SH0=SH1=SHc=0; double e=1/1.36330187862793;
   SC S; say("strip around the hole of r_h = 1 passes with one set of constants",coverS(I(1.0),I(e-1e-4,e+1e-4),2.75,3,0,C,S)&&cone(S),true);
   say("a strip that is too wide is rejected",strip(I(1.0),I(e-0.05,e+0.05),2.75),false);
   { SC W=S; W.kk=0.9; say("cone test: |g'| = 0.9 l' is rejected",cone(W),false); W=S; W.jj=0.6; say("cone test: |beta'| = 0.6 l' is rejected",cone(W),false); W=S; W.b1=0.5; say("cone test: |beta| = 0.5 is rejected",cone(W),false); W=S; W.mu1=4; say("cone test: r^2 = 4 f is rejected",cone(W),false); }
   say("the box of the hole itself is not declared non-flat",cover(I(1.0),I(e-1e-6,e+1e-6),6,C),false);
   say("a box beside the hole is declared non-flat (kappa smaller)",cover(I(1.0),I(e+1e-3,e+2e-3),12,C),true);
   say("a box beside the hole is declared non-flat (kappa larger)",cover(I(1.0),I(e-2e-3,e-1e-3),12,C),true);
   // Schwarzschild at p*: rho = 1/p*^2 and kappa = 1, that is eta = 1/rho = p*^2 (0.76765705009205 <= p*^2 <= 0.76765705009215, Lemma 23 of the paper)
   { double q=0.76765705009210,r=1/q; say("Schwarzschild at p* with its linear mode is not declared non-flat",cover(I(r),I(q-1e-6,q+1e-6),6,C),false);
     SC T; bool any=false; for(double x:{2.75,3.0,3.25,3.5}) if(!any){ T=SC(); any=coverS(I(r),I(q-1e-4,q+1e-4),x,5,0,C,T)&&cone(T); } say("strip around Schwarzschild at p* passes (its linear mode is the only one there)",any,true);
     say("Schwarzschild at m r_h = 1.1 p*: the linear perturbation is declared growing",cover(I(r/1.21),I(1.21*q-1e-4,1.21*q+1e-4),12,C),true); say("Schwarzschild at m r_h = 0.9 p*: the linear perturbation is declared growing",cover(I(r/0.81),I(0.81*q-1e-4,0.81*q+1e-4),12,C),true); }
   { Run R{I(1.0),I(1.0)}; bool st=true; for(int n=0;n<4;n++) st=st&&R.step(); double x=mid(R.o.x.v),f=mid(R.o.f.v),tol=wid(R.o.x.v)+wid(R.o.f.v)+1e-14; printf("  kappa = 1 at x = %.6f: f - (1 - 1/x) = %.2e, sum of the widths %.2e\n",x,f-(1-1/x),tol); say("kappa = 1: f = 1 - 1/x within the widths, and the widths are below 1e-4",st&&std::fabs(f-(1-1/x))<=tol&&tol<1e-4,true); }
   printf("RESULT %s (%d controls, %d wrong)\n",bad?"CONTROLS OPEN":"CONTROLS PASSED",num,bad); return bad!=0; }
 if(!strcmp(v[1],"all")){ // all first last : base cells [i/100,(i+1)/100], i = first..last-1 ; the theorem needs 0..278 (rho up to 2.78 > 1/0.36)
   int i0=c>3?atoi(v[2]):0,i1=c>3?atoi(v[3]):0; bool all=i1>i0; time_t t0=time(0); long nb=0; int open=0; for(int i=i0;i<i1;i++){ bool k=cell(i/100.0,(i+1)/100.0,0,nb); all=all&&k; open+=!k; fflush(stdout); }
   printf("RESULT cells %d..%d %s (%d of %d base cells open; common constants failed at some attempt in %d cells; boxes %ld, %ld s)\n",i0,i1,all?"ALL CERTIFIED":"NOT CERTIFIED",open,i1-i0,ONEFAIL,nb,(long)(time(0)-t0)); return all?0:1; }
 printf("RESULT unknown command\n"); return 2; }
