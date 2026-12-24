// First program for certificate (C): C++17, no libraries. Power series in zhat whose coefficients are power series in the two parameters (rho, eta) with rigorous remainders.
// Compile: c++ -O3 -ffp-contract=off -std=c++17 -o first first.cpp (on x86-64 with -march=x86-64-v3: fast fused multiply-add)     Run: ./first control ; ./first cell 2.75 2.8 ; ./first all PART PARTS     (VB=1 in the environment prints the attempts for the strips)
// The algebra W: power series in (u0,u1) on |u0|,|u1| <= 1 with the norm "sum of |coefficients|" (a Banach algebra).
// An element is stored as  polynomial (u0^i u1^j, i <= N0, i+j <= N1) + sum_k L[k] e_k + rest, norm(rest) <= R. The e_k are NS7 fixed but unknown elements of W with norm <= 1, the same
// for all quantities of one step (they carry the accumulated errors of the seven unknowns, so that these errors move with the linearized flow and not with its absolute values; see absorb()).
// The coefficients of degree i+j <= DL are kept as unevaluated sums c + e of two doubles (error-free sums and products), all others as one double.
// Rounding errors and cut products go into R. Every bound is a sum of nonnegative numbers and is enlarged by the factor UPF, which dominates the rounding of fewer than 10000 such operations.
#include <cmath>
#include <cfloat>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#ifndef N0
#define N0 5
#endif
#ifndef N1
#define N1 7
#endif
#ifndef ORD
#define ORD 28
#endif
#ifndef DL
#define DL 2
#endif
static_assert(FLT_EVAL_METHOD==0&&DBL_MANT_DIG==53,"doubles without extra digits are needed");
static const double UPF=1+1e-11, EPS=1.2e-16, TINY=1e-280; static const int PAIRS=(N0+1)*(N1+1); // coefficients of a product: at most PAIRS terms
static const int NS7=7;
// error-free: s + x = (new s) + result; a*b = result + e (no underflow: see rescale() below; what is lost by underflow is below TINY)
static inline double ts(double&s,double x){ double t=s+x,b=t-s,r=(s-(t-b))+(x-b); s=t; return r; }
static inline double tp(double a,double b,double&e){ double h=a*b; e=std::fma(a,b,-h); return h; }
static const double E1=4*EPS, E2=64*EPS*EPS; // one operation: relative errors of the coefficients of degree > DL, and of the sums c + e
struct W{ double c[N0+1][N1+1],e[DL+1][DL+1]; double L[NS7],Ls,vr,nh; double R,n; double A[N1+1],S[N1+1],A0[N0+1],S0[N0+1];
  W(){} W(double a){ zero(); c[0][0]=a; fin(); }
  void zero(){ for(int i=0;i<=N0;i++) for(int j=0;j<=N1;j++) c[i][j]=0; memset(e,0,sizeof(e)); for(int k=0;k<NS7;k++) L[k]=0; R=0; }
  void noerr(){ for(int k=0;k<NS7;k++) L[k]=0; R=0; fin(); }
  void fin(){ Ls=0; for(int k=0;k<NS7;k++) Ls+=std::fabs(L[k]); Ls*=UPF; for(int d=0;d<=N1;d++) A[d]=0; n=0; for(int i=0;i<=N0;i++){ A0[i]=0; for(int j=0;j<=N1-i;j++){ double a=std::fabs(c[i][j]); if(i+j<=DL) a+=std::fabs(e[i][j]); A[i+j]+=a; A0[i]+=a; } n+=A0[i]; } n*=UPF; double s=0; vr=0; for(int d=0;d<=N1;d++){ A[d]*=UPF; if(d) vr+=A[d]; if(d>DL) s+=A[d]; } vr*=UPF; nh=s*UPF; s=0; for(int i=0;i<=N0;i++) A0[i]*=UPF;
    for(int d=0;d<=N1;d++){ S[d]=s; s+=A[N1-d]; S[d]*=UPF; } s=0; for(int i=0;i<=N0;i++){ S0[i]=s*UPF; s+=A0[N0-i]; } }  // S[d] = sum of A[e] with d+e > N1
  double err()const{ return (Ls+R)*UPF; } double norm()const{ return (n+Ls+R)*UPF; } };
static inline void lowset(W&o,int i,int j,double h,double l){ o.e[i][j]=ts(h,l); o.c[i][j]=h; } // value h + l, |e| <= 2^-53 |c| afterwards
static inline void lin(W&o,const W&a,const W&b,double y){ for(int i=0;i<=N0;i++) for(int j=0;j<=N1;j++) o.c[i][j]=j<=N1-i?a.c[i][j]+y*b.c[i][j]:0; for(int i=0;i<=DL;i++) for(int j=0;j<=DL;j++) if(i+j<=DL){ double h=a.c[i][j],l=ts(h,y*b.c[i][j]); lowset(o,i,j,h,l+(a.e[i][j]+y*b.e[i][j])); } else o.e[i][j]=0;
  for(int k=0;k<NS7;k++) o.L[k]=a.L[k]+y*b.L[k]; o.R=(a.R+b.R+E1*(a.nh+a.Ls+b.nh+b.Ls)+E2*(a.n+b.n)+TINY)*UPF; o.fin(); } // y = 1 or -1
static inline W operator+(const W&a,const W&b){ W o; lin(o,a,b,1); return o; }
static inline W operator-(const W&a,const W&b){ W o; lin(o,a,b,-1); return o; }
static inline W operator*(double x,const W&a){ W o; o.zero(); for(int i=0;i<=N0;i++) for(int j=0;j<=N1-i;j++) o.c[i][j]=x*a.c[i][j]; for(int i=0;i<=DL;i++) for(int j=0;j<=DL-i;j++){ double t,h=tp(x,a.c[i][j],t); lowset(o,i,j,h,t+x*a.e[i][j]); }
  for(int k=0;k<NS7;k++) o.L[k]=x*a.L[k]; o.R=(std::fabs(x)*(a.R+E1*(a.nh+a.Ls)+E2*a.n)+TINY)*UPF; o.fin(); return o; } // x is taken as it is: no rounded constants here, 1/6 and 1/k are done by dv()
static inline W dv(const W&a,double m){ W o; o.zero(); for(int i=0;i<=N0;i++) for(int j=0;j<=N1-i;j++) o.c[i][j]=a.c[i][j]/m; for(int i=0;i<=DL;i++) for(int j=0;j<=DL-i;j++){ double t,h=a.c[i][j]/m,p=tp(h,m,t); lowset(o,i,j,h,(((a.c[i][j]-p)-t)+a.e[i][j])/m); } // the rest of a division is a double
  for(int k=0;k<NS7;k++) o.L[k]=a.L[k]/m; o.R=((a.R+E1*(a.nh+a.Ls)+E2*a.n)/m+TINY)*UPF; o.fin(); return o; } // a/m, m > 0 a number that is exactly represented
static inline double dv(double a,double m){ return a/m; }
struct Acc{ double c[N0+1][N1+1],ch[DL+1][DL+1],ce[DL+1][DL+1],L[NS7],t,m,mh; int k; Acc(){ memset(this,0,sizeof(*this)); }
  inline void low(int i,int j,double x,double xe,double y,double ye){ double t,h=tp(x,y,t); ce[i][j]+=ts(ch[i][j],h)+(t+(x*ye+xe*y)); }
  void add(const W&a,const W&b){ for(int i=0;i<=N0;i++) for(int k=0;k<=N0-i;k++){ int L=N1-i-k; double*o=c[i+k]; const double*x=a.c[i],*y=b.c[k]; for(int p=0;p<=L;p++){ double xp=x[p]; for(int q=0;q<=L-p;q++) o[p+q]+=xp*y[q]; } }
    for(int i=0;i<=DL;i++) for(int k=0;k<=DL-i;k++) for(int p=0;p<=DL-i-k;p++) for(int q=0;q<=DL-i-k-p;q++) low(i+k,p+q,a.c[i][p],a.e[i][p],b.c[k][q],b.e[k][q]);
    double x0=a.c[0][0],y0=b.c[0][0]; for(int i=0;i<NS7;i++) L[i]+=x0*b.L[i]+y0*a.L[i]; double s=a.R*(b.n+b.Ls+b.R)+(a.n+a.Ls)*b.R+a.vr*b.Ls+a.Ls*b.vr+a.Ls*b.Ls+EPS*(a.n*b.Ls+a.Ls*b.n); for(int d=0;d<=N1;d++) s+=a.A[d]*b.S[d]; for(int i=0;i<=N0;i++) s+=a.A0[i]*b.S0[i]; t+=s; m+=a.n*b.n;
    double T=b.nh; mh+=a.nh*b.n+a.n*b.Ls+a.Ls*b.n; for(int d=0;d<=DL;d++){ mh+=a.A[d]*T; T+=b.A[DL-d]; } k++; }                       // mh >= sum of |products| that belong to degrees > DL, and of those with L
  void add(const W&a,double x,double xe=0){ for(int i=0;i<=N0;i++) for(int j=0;j<=N1-i;j++) c[i][j]+=x*a.c[i][j]; for(int i=0;i<=DL;i++) for(int j=0;j<=DL-i;j++) low(i,j,a.c[i][j],a.e[i][j],x,xe); for(int i=0;i<NS7;i++) L[i]+=x*a.L[i]; double ax=std::fabs(x)*(1+EPS); t+=ax*a.R; m+=ax*a.n; mh+=ax*(a.nh+a.Ls); k++; } // the factor is x + xe, |xe| <= 2^-53 |x|
  W get(double f=1)const{ W o; memset(o.e,0,sizeof(o.e)); for(int i=0;i<=N0;i++) for(int j=0;j<=N1;j++) o.c[i][j]=j<=N1-i?f*c[i][j]:0; for(int i=0;i<=DL;i++) for(int j=0;j<=DL-i;j++) lowset(o,i,j,f*ch[i][j],f*ce[i][j]); for(int i=0;i<NS7;i++) o.L[i]=f*L[i];
    double u=(k*PAIRS+20)*EPS; o.R=(t+u*mh+8*u*u*m+TINY)*UPF; o.fin(); return o; } }; // f = 1 or -1. A coefficient is a sum of at most k*PAIRS products. For c + e: the numbers that are added to ce are the exact errors of single
    // operations and the products with the low parts, each at most 2^-53 m or 2^-53 |product|; so |ce| <= 2 u m, and the rounding errors of ce and the products xe*ye are at most 8 u^2 m together.
static inline W operator*(const W&a,const W&b){ Acc A; A.add(a,b); return A.get(); }
static W inv(const W&a){ W p(1/a.c[0][0]); W q=a; q.noerr(); for(int t=0;t<5;t++){ W r=W(2.0)-q*p; r.noerr(); p=p*r; p.noerr(); } for(int k=0;k<NS7;k++) p.L[k]=-a.L[k]*p.c[0][0]*p.c[0][0]; p.fin(); W e=W(1.0)-a*p; double r=e.norm(); if(!(r<0.9)){ p.R=INFINITY; return p; } p.R=((p.n+p.Ls)*r/(1-r)+TINY)*UPF; return p; }
struct I{ double l,h; I():l(0),h(0){} I(double a,double b):l(a),h(b){} };
struct Sub{ double c0,h0,c1,h1; };  // part of the box: u0 in c0 +- h0, u1 in c1 +- h1 (h slightly enlarged)
static I range(const W&a,const Sub&s){ double b[N0+1][N1+1],e[N0+1][N1+1]; // recentring: P(c+hv); all intermediate sums are bounded by the norm of P because |c|+h <= 1
  static double bin[12][12]; static bool ini=false; if(!ini){ for(int i=0;i<12;i++){ bin[i][0]=1; for(int j=1;j<=i;j++) bin[i][j]=bin[i-1][j-1]+(j<i?bin[i-1][j]:0); } ini=true; }
  double p0[N0+1],q0[N0+1],p1[N1+1],q1[N1+1]; p0[0]=q0[0]=p1[0]=q1[0]=1; for(int i=1;i<=N0;i++){ p0[i]=p0[i-1]*s.c0; q0[i]=q0[i-1]*s.h0; } for(int i=1;i<=N1;i++){ p1[i]=p1[i-1]*s.c1; q1[i]=q1[i-1]*s.h1; }
  for(int p=0;p<=N0;p++) for(int j=0;j<=N1;j++){ double x=0; for(int i=p;i<=N0&&i+j<=N1;i++) x+=bin[i][p]*p0[i-p]*a.c[i][j]; b[p][j]=x*q0[p]; }
  double rad=0; for(int p=0;p<=N0;p++) for(int q=0;q<=N1;q++){ double x=0; for(int j=q;j<=N1;j++) x+=bin[j][q]*p1[j-q]*b[p][j]; e[p][q]=x*q1[q]; if(p+q) rad+=std::fabs(e[p][q]); }
  // even terms v^2 lie in [0,1]: a small gain that is not used
  rad=(rad+a.Ls+a.R+1e-13*a.n+TINY)*UPF; /* the low parts e are at most 2^-53 n together: they are in 1e-13 n */ return I(e[0][0]-rad-EPS*2*std::fabs(e[0][0]),e[0][0]+rad+EPS*2*std::fabs(e[0][0])); }
// New error elements for a state y (NS7 unknowns). The errors sum_k L[i][k] e_k + rest_i are written as sum_j D_i q_ij d_j e'_j + (tiny rest), q close to an orthogonal matrix
// (Gram-Schmidt on the columns of L, longest first), D_i powers of two. With v = L e + rest, scaled by D: v = q (q^T v) + (1 - q q^T) v, and |(q^T v)_j| <= d_j. No property of q is assumed.
static void absorb(W*y){ const int n=NS7; double A[n][n],r[n],D[n],s[n],q[n][n],E[n][n]; int ord[n];
  for(int i=0;i<n;i++){ double e=y[i].err(); int k=0; frexp(e>1e-200?e:1e-200,&k); D[i]=ldexp(1.0,k); s[i]=0; for(int j=0;j<n;j++){ A[i][j]=y[i].L[j]/D[i]; s[i]+=std::fabs(A[i][j]); } r[i]=y[i].R/D[i]; s[i]=(s[i]+r[i])*UPF; if(!std::isfinite(s[i])) return; }
  double len[n]; for(int j=0;j<n;j++){ len[j]=0; for(int i=0;i<n;i++) len[j]+=A[i][j]*A[i][j]; ord[j]=j; } std::sort(ord,ord+n,[&](int a,int b){ return len[a]>len[b]; });
  for(int j=0;j<n;j++){ double v[n]; for(int i=0;i<n;i++) v[i]=A[i][ord[j]]; double l0=sqrt(len[ord[j]]); int tries=0; while(true){ for(int p=0;p<2;p++) for(int k=0;k<j;k++){ double c=0; for(int i=0;i<n;i++) c+=q[i][k]*v[i]; for(int i=0;i<n;i++) v[i]-=c*q[i][k]; } double l=0; for(int i=0;i<n;i++) l+=v[i]*v[i]; l=sqrt(l); if(l>1e-6*l0&&l>1e-20){ for(int i=0;i<n;i++) q[i][j]=v[i]/l; break; } if(tries>=n) return; for(int i=0;i<n;i++) v[i]=i==tries; tries++; l0=1; } }
  double d[n]; for(int j=0;j<n;j++){ d[j]=0; double a=0; for(int k=0;k<n;k++){ double c=0; for(int i=0;i<n;i++) c+=q[i][j]*A[i][k]; d[j]+=std::fabs(c); } for(int i=0;i<n;i++){ d[j]+=std::fabs(q[i][j])*r[i]; a+=std::fabs(q[i][j])*s[i]; } d[j]=(d[j]+3e-15*a)*UPF; }
  for(int i=0;i<n;i++) for(int j=0;j<n;j++){ double c=i==j; for(int k=0;k<n;k++) c-=q[i][k]*q[j][k]; E[i][j]=std::fabs(c)+1e-14; }
  for(int i=0;i<n;i++){ double t=0; for(int j=0;j<n;j++) t+=E[i][j]*s[j]; double a=0; for(int j=0;j<n;j++){ y[i].L[j]=D[i]*q[i][j]*d[j]; a+=std::fabs(y[i].L[j]); } y[i].R=(D[i]*t+8*EPS*a+TINY)*UPF; y[i].fin(); } }
// The scaled system: unknowns x,s,X,X1,b,g,w as functions of zhat; parameters lam, eta, del = 1-lam (elements of W, or doubles for the search of the curve)
template<class T> struct AC; // accumulators
template<> struct AC<W>{ Acc a; void add(const W&x,const W&y){ a.add(x,y); } void add(const W&x,double y){ a.add(x,y); } W get(double f=1){ return a.get(f); } }; // f = 1 or -1
template<> struct AC<double>{ double a=0; void add(double x,double y){ a+=x*y; } double get(double f=1){ return a*f; } };
static inline double inv(double a){ return 1/a; }
template<class T> struct St{ T v[7]; };
template<class T> struct Par{ T rho,lam,eta,del; };
template<class T> struct Jet{ T a[7][ORD+1]; T ir0,iX0; };
template<class T> static inline T conv(const T*a,const T*b,int k){ AC<T> c; for(int i=0;i<=k;i++) c.add(a[i],b[k-i]); return c.get(); }
template<class T> void jet(const St<T>&y,const Par<T>&P,Jet<T>&J,bool hor,int n=ORD){
  static T sr[ORD+2],r2[ORD+2],sr2[ORD+2],f[ORD+2],xi[ORD+2],c[ORD+2],srb[ORD+2],sg[ORD+2],m1[ORD+2],m2[ORD+2],xg[ORD+2];
  T *r=J.a[0],*s=J.a[1],*X=J.a[2],*X1=J.a[3],*b=J.a[4],*g=J.a[5],*w=J.a[6];
  for(int i=0;i<7;i++) J.a[i][0]=y.v[i];
  J.ir0=inv(r[0]); if(!hor) J.iX0=inv(X[0]);
  for(int k=0;k<=n;k++){ sr[k]=conv(s,r,k); r2[k]=conv(r,r,k); sr2[k]=conv(sr,sr,k); srb[k]=conv(sr,b,k);
    if(hor){ AC<T> a,cc; a.add(w[k],1.0); a.add(srb[k],-12.0); for(int j=1;j<=k;j++){ AC<T> t; t.add(X1[j],g[k-j]); a.add(t.get(),-2.0); cc.add(X[j],g[k-j]); } c[k]=cc.get();
      a.add(conv(sr,c,k),2.0); for(int i=2;i<=k;i++){ AC<T> t; t.add(X[i],g[k-i+1]); a.add(t.get(),-double(k-i+1)); }
      T gg=dv(a.get(),k+2); if(k>0) g[k]=gg; AC<T> ff; for(int i=1;i<=k;i++) ff.add(X[i],sr2[k-i]); f[k]=ff.get();
    } else { c[k]=conv(X,g,k); f[k]=conv(sr2,X,k); }
    if(k==n) break; double dk=k+1;
    { AC<T> a; a.add(f[k],-1.0); a.add(P.del*b[k],-1.0); if(k==0) a.add(P.lam,1.0); xi[k]=a.get(); }
    xg[k]=conv(X1,g,k); r[k+1]=dv(conv(r,sr,k),dk);
    { AC<T> a; a.add(dv(P.del*g[k],6),1.0); for(int i=1;i<=k;i++){ AC<T> t; t.add(r[i],sg[k-i]); a.add(t.get(),-1.0); } sg[k]=a.get()*J.ir0; s[k+1]=dv(sg[k],dk); }
    X[k+1]=dv(X1[k],dk);
    { AC<T> a; a.add(P.del*c[k],-1.0); a.add(xi[k],-6.0); if(k==0) a.add(P.lam,2.0); X1[k+1]=dv(a.get(),dk); }
    { AC<T> a; a.add(srb[k],-2.0); a.add(dv(xg[k],6),-1.0); b[k+1]=dv(a.get(),dk); }
    { AC<T> a; a.add(P.eta*r2[k],1.0); a.add(xi[k],1.0); a.add(conv(sr,X1,k),1.0); m1[k]=a.get(); } m2[k]=12.0*b[k]-2.0*c[k];
    w[k+1]=dv(conv(g,m1,k)+conv(sr2,m2,k),dk);
    if(!hor){ AC<T> e; e.add(w[k],1.0); e.add(xg[k],-2.0); e.add(conv(sr,c,k),2.0); e.add(srb[k],-12.0); for(int i=1;i<=k;i++){ AC<T> t; t.add(X[i],g[k+1-i]); e.add(t.get(),-double(k+1-i)); } g[k+1]=dv(e.get(),dk)*J.iX0; } } }
// weighted l1 norms for the tails in zhat: m[k] >= |a_k| rho^k for the orders below ORD, t >= sum over the orders >= ORD
struct NS{ double m[ORD+1]; double t; };
static NS operator+(const NS&a,const NS&b){ NS c; for(int k=0;k<=ORD;k++) c.m[k]=(a.m[k]+b.m[k])*UPF; c.t=(a.t+b.t)*UPF; return c; }
static NS operator*(const NS&a,const NS&b){ NS c; double sa=0,sb=0,suf=0,t=0; for(int k=0;k<=ORD;k++){ double s=0; for(int i=0;i<=k;i++) s+=a.m[i]*b.m[k-i]; c.m[k]=s*UPF; sa+=a.m[k]; sb+=b.m[k]; }
  for(int i=1;i<=ORD;i++){ suf+=b.m[ORD+1-i]; t+=a.m[i]*suf; } t+=a.t*sb+sa*b.t+a.t*b.t; c.t=t*UPF; return c; }
static NS smul(double s,const NS&a){ NS c; for(int k=0;k<=ORD;k++) c.m[k]=a.m[k]*s*UPF; c.t=a.t*s*UPF; return c; }
static NS cst(const W&a){ NS c; for(int k=0;k<=ORD;k++) c.m[k]=0; c.m[0]=a.norm(); c.t=0; return c; }
static NS shift(const NS&a,double rho){ NS c; c.m[0]=0; for(int k=0;k<ORD;k++) c.m[k+1]=a.m[k]*rho*UPF; c.t=(a.t+a.m[ORD])*rho*UPF; return c; } // z*a
static NS poly(const double*nr,double rho){ NS c; double p=1; for(int k=0;k<=ORD;k++){ c.m[k]=k<ORD?nr[k]*p*UPF:0; p*=rho*UPF; } c.t=0; return c; }
static double top(const NS&a){ return (a.m[ORD]+a.t)*UPF; }                 // orders >= ORD
static double top1(const NS&a){ return (a.m[ORD-1]+a.m[ORD]+a.t)*UPF; }      // orders >= ORD-1: needed for a_{k+1} = F_k/(k+1), k+1 >= ORD
struct Norms{ double q[7][ORD+1],u[ORD+1],Y[ORD+1],xh[ORD+1],mm[ORD+1]; double lam,eta,del; bool hor; };
static void norms(const Jet<W>&J,const Par<W>&P,bool hor,Norms&N){ static W u[ORD+1],Y[ORD+1],xh[ORD+1],t1[ORD+1]; N.hor=hor;
  for(int i=0;i<7;i++) for(int k=0;k<=ORD;k++) N.q[i][k]=J.a[i][k].norm();
  auto invs=[&](const W*a,const W&i0,W*o,int n){ o[0]=i0; for(int k=1;k<=n;k++){ AC<W> c; for(int i=1;i<=k;i++) c.add(a[i],o[k-i]); o[k]=c.get(-1.0)*i0; } };
  invs(J.a[0],J.ir0,u,ORD-1); if(!hor) invs(J.a[2],J.iX0,Y,ORD-1); else { for(int k=0;k<ORD;k++) xh[k]=J.a[2][k+1]; invs(xh,inv(xh[0]),Y,ORD-1); for(int k=0;k<ORD;k++) t1[k]=conv(xh,xh,k); for(int k=0;k<ORD;k++) N.mm[k]=conv(t1,J.a[5],k).norm(); for(int k=0;k<ORD;k++) N.xh[k]=xh[k].norm(); }
  for(int k=0;k<ORD;k++){ N.u[k]=u[k].norm(); N.Y[k]=Y[k].norm(); } }
// del[i] >= sum_{k>=ORD} |a_k| rho^k for the seven unknowns; the same self-map argument as in the text, in the algebra W
static bool tails(const Norms&N,const Par<W>&P,double rho,double del[7]){ bool hor=N.hor;
  NS nr=poly(N.q[0],rho),nu=poly(N.u,rho),ns=poly(N.q[1],rho),nX1=poly(N.q[3],rho),nb=poly(N.q[4],rho),ng=poly(N.q[5],rho),nw=poly(N.q[6],rho),nX=poly(N.q[2],rho),nY=poly(N.Y,rho),nxh,nm; if(hor){ nxh=poly(N.xh,rho); nm=poly(N.mm,rho); }
  NS lam=cst(P.lam),eta=cst(P.eta),dl=cst(P.del); NS*un[9]={&nr,&nu,&ns,&nX1,&nb,&nw,hor?&nxh:&nX,hor?&nm:&ng,&nY};
  double fl[9]; for(int i=0;i<9;i++){ fl[i]=0; for(int k=0;k<4;k++) fl[i]=std::max(fl[i],un[i]->m[k]); un[i]->t=un[i]->m[ORD-1]+1e-14*fl[i]+1e-250; } // first guess, relative to the size of the unknown
  double q=rho/ORD*UPF;
  for(int it=0;it<12;it++){ if(hor){ NS gg=(nY*nY)*nm; ng.t=top(gg); nX=shift(nxh,rho); }
    NS sr=ns*nr,sr2=sr*sr,c=nX*ng,xi=lam+sr2*nX+dl*nb,x1g=nX1*ng,srb=sr*nb,y2=nY*nY; double nt[9];
    nt[0]=top1(nr*sr)*q; nt[1]=top1(ns)*q; nt[2]=top1(dl*ng*nu)*(q/6*UPF); nt[3]=top1(dl*c+smul(6,xi))*q; nt[4]=top1(smul(2,srb)+smul(1.0/6*UPF,x1g))*q; nt[5]=top1(ng*(eta*(nr*nr)+xi+sr*nX1)+sr2*(smul(12,nb)+smul(2,c)))*q;
    NS G=nw+smul(2,sr*c)+smul(12,srb);
    if(hor){ nt[6]=top(nX1)/(ORD+1); nt[7]=top(nxh*G)/(ORD+2); nt[8]=top(nX1*y2)/(ORD+1); } else { nt[6]=top1(nX1)*q; nt[7]=top1(nY*(G+smul(2,x1g)))*q; nt[8]=top1(nX1*y2)*q; }
    bool in=true; for(int i=0;i<9;i++){ nt[i]*=UPF; if(!std::isfinite(nt[i])||nt[i]>1e100) return false; if(!(nt[i]<=un[i]->t)) in=false; }
    if(in){ double o[7]={nr.t,ns.t,hor?top(nX):nX.t,nX1.t,nb.t,ng.t,nw.t}; for(int i=0;i<7;i++) del[i]=o[i]*UPF; return true; }
    for(int i=0;i<9;i++) un[i]->t=nt[i]*(it<3?1.3:1.7)+1e-15*fl[i]+1e-250; }
  return false; }
static double TH=0.25,RF=0.95,XMAX=60; static int LEVMAX=5; static int NSUB=2,G0=2,G1=8; static long NRUN=0,NSTEP=0; static int VB=0,ABS=1,TRY=60; static bool DUMP=false;
// a box: rho in rm +- hr, eta = curve(rho) + v, v in vm +- hv; curve(rho) = e[0]+e[1]t+e[2]t^2+e[3]t^3, t = rho-rc
struct Curve{ double rc,e[4]; };
struct Box{ double r0,r1,v0,v1; };
struct Geo{ double rm,hr,vm,hv; };
static Geo geo(const Box&b){ Geo g; g.rm=0.5*(b.r0+b.r1); g.hr=std::max(b.r1-g.rm,g.rm-b.r0)*UPF+(b.r1>b.r0?4e-16*std::fabs(g.rm):0); g.vm=0.5*(b.v0+b.v1); g.hv=std::max(b.v1-g.vm,g.vm-b.v0)*UPF+(b.v1>b.v0?4e-16*std::fabs(g.vm):0); return g; }
template<class T> static void start(const T&rho,const T&v,const Curve&C,Par<T>&P,St<T>&y){ T t=rho-T(C.rc); P.rho=rho; P.eta=T(C.e[0])+t*(T(C.e[1])+t*(T(C.e[2])+t*T(C.e[3])))+v; P.lam=P.rho*P.eta; P.del=T(1.0)-P.lam;
  y.v[0]=T(1.0); y.v[1]=T(1.0); y.v[2]=T(0.0); y.v[3]=T(1.0); y.v[4]=T(-1.0); y.v[5]=3.0*P.eta; y.v[6]=6.0*P.eta-T(12.0); }
template<class T> struct Obs{ T x,s,X1,f,b,c,B,N,q,p,PP,sx,yy,Q,r2; };
template<class T> static void obs(const St<T>&y,const Par<T>&P,Obs<T>&o){ o.x=y.v[0]; o.s=y.v[1]; o.X1=y.v[3]; o.sx=o.s*o.x; o.f=o.sx*o.sx*y.v[2]; o.b=y.v[4]; o.B=P.del*o.b; o.c=y.v[2]*y.v[5]; T xi=P.lam-o.f-o.B; o.N=(-1.0)*(o.sx*o.X1); o.Q=P.del*o.c; o.q=o.Q+6.0*xi;
  o.p=P.del*y.v[6]-6.0*(o.sx*xi); T x2=o.x*o.x; o.r2=P.eta*x2; o.PP=6.0*(o.r2*o.sx)-o.p; o.yy=o.c*o.sx+y.v[6]; } // yy = y*(s x)
static inline I rg(const W&a,const Sub&s){ return range(a,s); } static inline I rg(double a,const Sub&){ return I(a,a); }
// end sets of the text: 'P','E','Y','T' or 0. All numbers are hatted (divided by kappa); every test is a true comparison of a rigorous range, so NaN never accepts.
template<class T> static char endset(const Obs<T>&o,const Par<T>&P,const Sub&S){
  I s=rg(o.s,S),b=rg(o.b,S),c=rg(o.c,S); bool sp=s.l>0; auto lo=[&](const T&a){ return rg(a,S).l; }; auto hi=[&](const T&a){ return rg(a,S).h; };
  if(rg(o.X1,S).l>0){ if(hi(o.q)<0&&hi(o.p)<0&&lo(o.PP)>0) return 'E'; }
  if(!sp) return 0;
  if(lo(o.Q)>0&&lo(o.p)>=0&&lo(o.q-4.0*P.lam)>=0) return 'P';
  I d=rg(P.del,S),rho=rg(P.rho,S);
  if(b.h<0&&c.l>0){ if(!(lo(o.yy)>=0)) return 0; if(!(rho.h<3||lo(o.PP)>0)) return 0;
    if(d.h>=0){ if(!(lo(3.0*o.r2-2.0*P.lam)>=0)) return 0; }
    bool F=false; if(d.l<0){ double x=rg(o.X1,S).l,p=hi(o.p),q=hi(o.q-2.0*P.lam); F=x>0&&p<0&&(q<=0||q*q*UPF<-2*p*x); }  // Lemma F: H' < 0 for ever
    if(d.l<0&&!F){ if(!(lo(o.q)>=0||hi(o.p)<0)) return 0; if(!(rho.h<=1.125||(lo(o.r2-2.0*P.lam)>=0&&lo(o.r2-4.0*o.f)>0&&lo(P.lam-o.f)>=0))) return 0; } return F?'F':'Y'; }
  if(!(lo(o.N)>0)) return 0; bool pp=b.l>0&&c.l>0,mm=b.h<0&&c.h<0; if(!pp&&!mm) return 0;
  bool pos=(d.h>0&&pp)||(d.l<0&&mm),neg=(d.h>0&&mm)||(d.l<0&&pp); // B > 0 or B < 0 possible
  if(pos){ if(!(lo(3.0*o.r2-2.0*P.lam)>=0)) return 0; T c4=o.c-4.0*o.b; bool four=pp?lo(c4)>=0:hi(c4)<=0; if(!four&&!(lo(P.lam-(pp?1.0:-1.0)*(o.B))>=0&&lo(P.lam+(pp?1.0:-1.0)*(o.B))>=0&&lo(o.r2-4.0*o.f)>0&&lo(9.0*o.r2-16.0*P.lam)>=0)) return 0; }
  if(neg){ if(!((lo(o.q)>=0||hi(o.p)<0)&&lo(o.r2-4.0*o.f)>0&&lo(o.r2-2.0*P.lam)>=0&&lo(o.r2-P.lam-o.f+o.B)>=0&&lo(o.r2-P.lam-o.f-o.B)>=0)) return 0; }
  return 'T'; }
// Taylor steps
static double powr(double a,int n){ double p=1; for(int i=0;i<n;i++) p*=a*UPF; return p; }
// Change of the unit of zhat by a power of two c: (x,s,X,X1,b,g,w) -> (x,cs,X/c^2,X1/c,b,c^2 g,cw), zhat -> zhat/c. The system is invariant, the factors are exact, and all tests in endset() and strip()
// are signs or ratios that do not change. For large rho X grows like zhat^2 over many steps; with this change the radius of convergence stays near 1, and there is no underflow.
static void rescale(W*y,double c){ static const int ex[7]={0,1,-2,-1,0,2,1}; for(int i=0;i<7;i++){ double f=1; for(int k=0;k<std::abs(ex[i]);k++) f*=ex[i]>0?c:1/c; W&a=y[i]; for(int p=0;p<=N0;p++) for(int q=0;q<=N1;q++) a.c[p][q]*=f; for(int p=0;p<=DL;p++) for(int q=0;q<=DL;q++) a.e[p][q]*=f; for(int k=0;k<NS7;k++) a.L[k]*=f; a.R=(a.R*f+TINY)*UPF; a.fin(); } }
// Length of a step as a part of the radius R_0 of the series: at most 0.4; shorter for a narrow box, so that the cut of the series, of size th^ORD, stays small compared with the width of the box.
static double steplen(double hv){ return std::min(0.4,TH*pow(std::max(hv,1e-13)/1e-11,1.0/ORD)); }
struct Run{ Par<W> P; St<W> y; bool hor; double rho,z,unit,th; int steps; double T[7];
  static Jet<W>&J(){ static Jet<W> j; return j; }
  Run(const Box&b,const Curve&C):hor(true),rho(0.1),z(0),unit(1),steps(0){ Geo g=geo(b); th=steplen(g.hv); W r(g.rm),v(g.vm); r.c[1][0]=g.hr; r.fin(); v.c[0][1]=g.hv; v.fin(); start(r,v,C,P,y); NRUN++; }
  bool prepare(){ static Norms N; jet(y,P,J(),hor); NSTEP++; norms(J(),P,hor,N); double q=0; for(int i=0;i<7;i++){ double a0=1e-250,p=1; for(int k=0;k<4;k++){ a0=std::max(a0,N.q[i][k]*p); p*=rho; } for(int k=ORD-4;k<ORD;k++) q=std::max(q,pow(N.q[i][k]/a0,1.0/k)); } if(!(std::isfinite(q)&&q>0)) return false;
    double r=RF/q; /* close to the horizon the series of 1/X has the radius z, much smaller than that of the unknowns: up to 60 trials (factor 0.88 each) */ for(int t=0;t<TRY;t++,r*=0.88) if(tails(N,P,r,T)){ rho=r; return true; } return false; }
  void eval(double h,St<W>&Y){ double zk[ORD],ze[ORD]; zk[0]=1; ze[0]=0; for(int k=1;k<ORD;k++){ double t,p=tp(zk[k-1],h,t); ze[k]=ts(p,t+ze[k-1]*h); zk[k]=p; } double rem=powr(h/rho,ORD); for(int i=0;i<7;i++){ Acc a; for(int k=0;k<ORD;k++) a.add(J().a[i][k],zk[k],ze[k]); W w=a.get(); w.R=(w.R+rem*T[i])*UPF; w.fin(); Y.v[i]=w; } }
  void next(St<W>&Y,double h){ if(ABS) absorb(Y.v); z+=h*unit; steps++; hor=false; int e=0; frexp(rho,&e); if(e>1||e<-1){ double c=ldexp(1.0,e); rescale(Y.v,c); unit*=c; rho/=c; } y=Y; } // z: zhat in the first unit, only for the output and for runto()
};
// all digits of a state (hexadecimal): polynomial, low parts, bound of everything else; read by containment.py
static void dump(const char*t,double z,double unit,const St<W>&y){ printf("%s %a %a\n",t,z,unit); for(int i=0;i<7;i++){ printf("U"); for(int p=0;p<=N0;p++) for(int q=0;q<=N1-p;q++) printf(" %a",y.v[i].c[p][q]); printf(" |"); for(int p=0;p<=DL;p++) for(int q=0;q<=DL-p;q++) printf(" %a",y.v[i].e[p][q]); printf(" | %a\n",y.v[i].err()); } }
static bool sane(const St<W>&y){ for(int i=0;i<7;i++) if(!(y.v[i].norm()<1e100)) return false; return true; }
static double relR(const St<W>&y){ double m=0; for(int i=0;i<7;i++) m=std::max(m,y.v[i].err()); return m; }
static Sub subbox(int i,int j){ Sub s; s.h0=(1.0/G0)*UPF; s.c0=-1+(2*i+1.0)/G0; s.h1=(1.0/G1)*UPF; s.c1=-1+(2*j+1.0)/G1; return s; }
struct Cnt{ long box=0,cE=0,cT=0,cP=0,cY=0,cF=0; double mr=1e9,mv=1e9; };
// follows the box; und[] = sub-boxes not yet decided; true if all decided. side: 0 split rho, 1 split v
static bool follow(const Box&b,const Curve&C,std::vector<char>&und,int&side,Cnt&K,int maxn=600){ Run R(b,C); int left=0; for(char c:und) left+=c; side=1; K.box++;
  for(int n=0;n<maxn;n++){ if(!R.prepare()){ if(VB>2) printf("     prepare fails at step %d z %.4g rho %.3g; relative errors x %.2g s %.2g X %.2g X1 %.2g b %.2g g %.2g w %.2g\n",n,R.z,R.rho,R.y.v[0].err()/R.y.v[0].n,R.y.v[1].err()/R.y.v[1].n,R.y.v[2].err()/R.y.v[2].n,R.y.v[3].err()/R.y.v[3].n,R.y.v[4].err()/R.y.v[4].n,R.y.v[5].err()/R.y.v[5].n,R.y.v[6].err()/R.y.v[6].n); break; } double h=R.th*R.rho; St<W> Y; Obs<W> o; bool good=true;
    for(int q=R.hor?NSUB:1;q<=NSUB&&left;q++){ R.eval(h*q/NSUB,Y); if(!sane(Y)){ good=false; break; } obs(Y,R.P,o); for(int i=0;i<G0;i++) for(int j=0;j<G1;j++) if(und[i*G1+j]){ char e=endset(o,R.P,subbox(i,j)); if(e){ und[i*G1+j]=0; left--; (e=='E'?K.cE:e=='T'?K.cT:e=='P'?K.cP:e=='F'?K.cF:K.cY)++; } } }
    if(VB>2){ I x=range(o.x,Sub{0,1,0,1}); printf("     step %d z %.4g rho %.3g x [%.3f,%.3f] X %.2g s %.2g rel.err %.1e %.1e left %d  c %.3g (u0 %.2g u1 %.2g) b %.3g (u0 %.2g u1 %.2g)\n",n,R.z+h,R.rho,x.l,x.h,Y.v[2].c[0][0],Y.v[1].c[0][0],Y.v[2].err()/Y.v[2].n,Y.v[1].err()/Y.v[1].n,left,o.c.c[0][0],o.c.A0[1],o.c.n-o.c.A0[1]-o.c.A0[2]-o.c.A0[3]-std::fabs(o.c.c[0][0]),o.b.c[0][0],o.b.A0[1],o.b.n-o.b.A0[1]-o.b.A0[2]-o.b.A0[3]-std::fabs(o.b.c[0][0])); }
    if(!left) return true; if(!good) break; double s0=o.c.A0[1]+o.b.A0[1],s1=0; for(int j=1;j<=N1;j++) s1+=std::fabs(o.c.c[0][j])+std::fabs(o.b.c[0][j]); side=s0>s1?0:1; R.next(Y,h); }
  return false; }
static bool cover(const Box&b,const Curve&C,int depth,Cnt&K){ std::vector<char> u(G0*G1,1); int side; if(follow(b,C,u,side,K)) { K.mr=std::min(K.mr,b.r1-b.r0); K.mv=std::min(K.mv,b.v1-b.v0); return true; }
  if(VB>1) printf("   not decided: rho [%.6f,%.6f] v [%.4g,%.4g] side %d depth %d\n",b.r0,b.r1,b.v0,b.v1,side,depth);
  if(depth==0){ printf("  UNDECIDED rho [%.8f,%.8f] v [%.6g,%.6g]\n",b.r0,b.r1,b.v0,b.v1); return false; }
  Box a=b,c=b; bool ua=false,uc=false; if(side==0){ a.r1=c.r0=0.5*(b.r0+b.r1); for(int j=0;j<G1;j++) for(int i=0;i<G0;i++) if(u[i*G1+j]) (i<G0/2?ua:uc)=true; } else { a.v1=c.v0=0.5*(b.v0+b.v1); for(int i=0;i<G0;i++) for(int j=0;j<G1;j++) if(u[i*G1+j]) (j<G1/2?ua:uc)=true; }
  if(ua&&!cover(a,C,depth-1,K)) return false; if(uc&&!cover(c,C,depth-1,K)) return false; return true; }
// Lemma C with numbers
static bool cone(double b1,double m1,double mu1,double kk,double jj){ if(!(b1<1&&m1<3&&mu1>4&&kk<1&&jj<1)) return false;
  double K=4,nm=0,m0=0,mu0=0; for(int t=0;t<30;t++){ m0=std::max(1.0,m1)*exp(K*b1)*(1+1e-12); nm=3-m0-b1; if(nm<=2*b1+0.05) return false; double Kn=std::max(1/(1-b1),2/(nm-2*b1))*(1+1e-12); if(Kn<=K&&t>5) break; K=std::max(Kn,t<5?0:K)*(1+1e-9); if(t==29) return false; }
  m0=std::max(1.0,m1)*exp(K*b1)*(1+1e-12); nm=3-m0-b1; mu0=mu1*exp(-K*b1)*(1-1e-12); if(!(mu0>=4*(1+b1)*1.0000001&&mu1/m1>=4*(1+b1)*1.0000001)) return false;
  { double In=6/(mu0-1); if(!(3-exp(In/3)*(1+b1+In/2)>1e-6)) return false; }
  double c=sqrt(mu0-4), cg=m0*std::max(1.0,(2/nm)*(1+(m0+2*b1)/nm)), cb=std::max(1.0,4/nm+2*m0/nm/nm+4*b1/nm/nm);
  for(double k=0.02;k<0.9;k+=0.02) for(double j=0.01;j<0.6;j+=0.01){ if(!(k>=kk&&j>=jj)) continue;
    double a1=1-k*(mu0/(mu0-4)+m0/nm)-j/nm, a2=1-3*b1/nm/nm-k*(m0/nm+3*m0*b1/nm/nm/nm)-j*((m0+b1)/nm/nm+3*b1/nm/nm/nm), a0=k*cg+j*cb;
    auto pos=[&](double A,double B,double C){ return A>1e-6&&B>1e-6&&2*sqrt(A*B)*c>C+1e-6; };
    if(!pos(a1,a2,a0)) continue; if(!pos(k*a1,k*a2-(2/nm)*(j+b1),j+k*a0)) continue;
    if(!pos(j*a1,j*(1-3*b1/nm)+j*a2-b1*(1+2*b1/nm)-b1*m0*k/nm,j*a0+b1*m0*k-j*(1-2*b1))) continue; return true; }
  return false; }
struct SC{ double b1=0,m1=0,mu1=1e300,kk=0,jj=0; bool ok=true; void add(const SC&o){ if(!o.ok) ok=false; b1=std::max(b1,o.b1); m1=std::max(m1,o.m1); mu1=std::min(mu1,o.mu1); kk=std::max(kk,o.kk); jj=std::max(jj,o.jj); } };
static bool cone(const SC&c){ return c.ok&&cone(c.b1,c.m1,c.mu1,c.kk,c.jj); }
static const double THD=0.9; // the strip uses |u1| <= THD; derivative in u1 there: remainder <= R*max_j j*THD^(j-1) < 3.9 R
static W du1(const W&a){ W o; o.zero(); for(int i=0;i<=N0;i++) for(int j=1;j<=N1-i;j++) o.c[i][j-1]=j*a.c[i][j]; o.R=(3.9*a.err()+20*EPS*a.n+TINY)*UPF; o.fin(); return o; } // the low parts are left out: j 2^-53 |c|, j <= 7
static double mg(const I&a){ return std::max(std::fabs(a.l),std::fabs(a.h)); }
// strip: rho in [r0,r1], |v-vm| <= hv*THD. Returns the constants of Lemma C at x = x1 (ok = false if one of the sign conditions is not proved). lp = l' at the centre
static const char*WHY="";
static SC strip(const Box&bx,const Curve&C,double x1,double&lp){ SC S; S.ok=false; lp=0; Run R(bx,C); Geo gg=geo(bx); double hv=gg.hv;
  for(int n=0;n<600;n++){ if(!R.prepare()){ WHY="tails"; return S; } Jet<W>&J=R.J(); auto xc=[&](double z){ double a=J.a[0][ORD-1].c[0][0]; for(int k=ORD-2;k>=0;k--) a=a*z+J.a[0][k].c[0][0]; return a; };
    if(xc(R.th*R.rho)<x1){ St<W> Y; R.eval(R.th*R.rho,Y); if(!sane(Y)){ WHY="size"; return S; } R.next(Y,R.th*R.rho); continue; }
    double lo=R.hor?0:-0.2*R.rho,hi=R.th*R.rho; for(int t=0;t<60;t++){ double m=0.5*(lo+hi); (xc(m)<x1?lo:hi)=m; } W Z(0.5*(lo+hi)); W D;
    auto at=[&](int i,const W&Z0,bool der){ double zn=Z0.norm(),th=zn/R.rho*UPF; W a=der?double(ORD-1)*J.a[i][ORD-1]:J.a[i][ORD-1]; for(int k=ORD-2;k>=(der?1:0);k--) a=a*Z0+(der?double(k)*J.a[i][k]:J.a[i][k]); double t=der?R.T[i]/R.rho*ORD*powr(th,ORD-1):R.T[i]*powr(th,ORD); a.R=(a.R+t*UPF)*UPF; a.fin(); return a; };
    for(int t=0;t<4;t++){ W x=at(0,Z,false)-W(x1); D=inv(at(0,Z,true)); D.noerr(); Z=Z-x*D; Z.R=0; Z.fin(); }
    double zn=Z.norm(); if(!(zn<0.6*R.rho)){ WHY="range of z"; return S; }
    double d=(at(0,Z,false)-W(x1)).norm(), a=(W(1.0)-D*at(0,Z,true)).norm(), Dn=D.norm(), e=3*Dn*d+1e-15, tau=(zn+e)*UPF, C2=0,pw=1; for(int k=2;k<ORD;k++){ C2+=J.a[0][k].norm()*0.5*k*(k-1)*pw; pw*=tau*UPF; } C2=(C2+R.T[0]/R.rho/R.rho*0.5*ORD*(ORD-1)*powr(tau/R.rho,ORD-2)*UPF)*UPF; // ORD^2 th^ORD decreases for th < 0.9
    if(!(tau<0.7*R.rho&&a<0.5&&(Dn*d+a*e+Dn*C2*e*e)*UPF<=e&&a+2*Dn*C2*e<0.9)){ WHY="Newton"; return S; } W Zs=Z; Zs.R=e; Zs.fin();
    St<W> Y; Y.v[0]=W(x1); for(int i=1;i<7;i++) Y.v[i]=at(i,Zs,false); if(DUMP) dump("AT",x1,R.unit,Y); Obs<W> o; obs(Y,R.P,o);
    W cu=du1(o.c),bu=du1(o.b),fu=du1(o.f),Bu=du1(o.B); W Ln=bu*o.c-cu*o.b, bc=(-1.0)*(o.b*o.c), Gn=fu*R.P.eta-o.f*du1(R.P.eta), Bn=Bu*o.f-o.B*fu; S.ok=true; lp=Ln.c[0][0]/bc.c[0][0]/hv; // l_u = Ln/bc with Ln, bc > 0
    if(VB>2) printf("    strip x1 %.3f steps %d R %.2e e %.2e l' %.4g\n",x1,n,relR(Y),e,lp);
    for(int i=0;i<G0;i++) for(int j=0;j<G1;j++){ Sub s=subbox(i,j); s.c1*=THD; s.h1=s.h1*THD*UPF; I b=range(o.b,s),c=range(o.c,s),N=range(o.N,s),f=range(o.f,s),L=range(Ln,s),q=range(bc,s),B=range(o.B,s),sr=range(o.s,s),et=range(R.P.eta,s),del=range(R.P.del,s);
      if(!(sr.l>0&&b.h<0&&c.l>0&&N.l>0&&f.l>0&&L.l>0&&et.l>0)){ S.ok=false; WHY=b.h<0&&c.l>0?(L.l>0?"s N f":"l'"):"b<0<c"; return S; } if(del.l<0&&!(range(o.q,s).l>=0||range(o.p,s).h<0)){ S.ok=false; WHY="q p"; return S; }
      SC t; t.b1=mg(B)/f.l*UPF; t.m1=range(R.P.lam,s).h/f.l*UPF; t.mu1=et.l*x1*x1/f.h/UPF/UPF; t.kk=mg(range(Gn,s))*q.h/(L.l*f.l*et.l)*UPF; t.jj=mg(range(Bn,s))*q.h/(L.l*f.l*f.l)*UPF; S.add(t); }
    return S; }
  WHY="steps"; return S; }
// search of the curve in doubles (no proof)
static char EV=0; static double EX=0;
static int side(double rho,double eta){ EV='?'; EX=0; Curve C{rho,{eta,0,0,0}}; Par<double> P; St<double> y; start(rho,0.0,C,P,y); bool hor=true; static Jet<double> J; for(int n=0;n<900;n++){ jet(y,P,J,hor,ORD); double q=0; static double rp; if(hor) rp=0.1; for(int i=0;i<7;i++){ double a0=1e-250,p=1; for(int k=0;k<4;k++){ a0=std::max(a0,std::fabs(J.a[i][k])*p); p*=rp; } for(int k=ORD-4;k<ORD;k++) q=std::max(q,pow(std::fabs(J.a[i][k])/a0,1.0/k)); }
    double h=0.25/q; rp=1/q; St<double> Y; for(int i=0;i<7;i++){ double a=J.a[i][ORD]; for(int k=ORD-1;k>=0;k--) a=a*h+J.a[i][k]; Y.v[i]=a; } y=Y; hor=false; Obs<double> o; obs(y,P,o); if(VB>3) printf("x %.4f s %.4g X %.4g X1 %.4g f/lam %.4g b %.4g c %.4g N %.4g q %.4g p %.4g P %.4g yy %.4g r2 %.4g\n",o.x,o.s,y.v[2],o.X1,o.f/P.lam,o.b,o.c,o.N,o.q,o.p,o.PP,o.yy,o.r2/P.lam); if(!std::isfinite(o.c)) return 0; EX=o.x; EV='+'; if(o.b>0&&o.c>0) return 1; EV='-'; if(o.c<0&&o.b<0) return -1; char e=endset(o,P,Sub{0,0,0,0}); EV=e; if(e=='E') return o.c<0?-1:1; if(e) return 1; if(!(o.s>0)){ EV='s'; return o.c<0?-1:1; } } return 0; }
static double etastar(double rho){ double lo=0.3,hi=2; for(int t=0;t<55;t++){ double m=0.5*(lo+hi); int s=side(rho,m); if(s==0) break; if(s<0) lo=m; else hi=m; } return 0.5*(lo+hi); }
static Curve curve(double r0,double r1){ Curve C; C.rc=0.5*(r0+r1); double h=0.5*(r1-r0); double a[4],t[4]={-0.9238795,-0.3826834,0.3826834,0.9238795}; for(int i=0;i<4;i++) a[i]=etastar(std::max(0.0,C.rc+h*t[i])); double d[4]; for(int i=0;i<4;i++) d[i]=a[i]; for(int m=1;m<4;m++) for(int i=3;i>=m;i--) d[i]=(d[i]-d[i-1])/(t[i]-t[i-m]); // Newton to monomials in t
  double p[4]={d[3],0,0,0}; for(int m=2;m>=0;m--){ for(int i=3;i>0;i--) p[i]=p[i-1]-t[m]*p[i]; p[0]=d[m]-t[m]*p[0]; } double s=1; for(int i=0;i<4;i++){ C.e[i]=p[i]*s; s/=h; } return C; }
static const double ETAMAX=2*(1+1e-9); // every black hole has eta < 2 (Theorem 1)
struct Tot{ long box=0,strips=0; int cells=0; double tmax=0; };
#ifndef DEPTH
#define DEPTH 20 // how often a box beside the strip may be halved. Only a limit of the search: a box that is still undecided then is reported as open. In interval-tests-86b it was 12.
#endif
// one cell; halves itself if necessary. The printed line contains everything that the second program needs.
static bool cell(double r0,double r1,int lev,Tot&T){ clock_t t0=clock(); Curve C=curve(r0,r1); double w=0,x1=0; SC S; bool ok=false; const char*why="";
  double hp=1e-6,lp=0; int tried=0; for(double x=std::max(2.25,2.7*sqrt(C.rc));x<=XMAX&&!ok&&tried<3;x*=1.05){ SC P=strip(Box{C.rc,C.rc,-hp,hp},C,x,lp); T.strips++; if(!(lp>1)){ why=WHY; if(P.ok) continue; if(hp<1e-17){ hp=1e-9; continue; } hp*=0.1; x/=1.05; continue; } if(hp*lp>0.03){ hp=0.01/lp; x/=1.05; continue; } if(!cone(P)) continue; tried++;
    for(double q:{0.6,0.3,0.1}){ double hv=q/lp/THD,l2; S=strip(Box{r0,r1,-hv,hv},C,x,l2); T.strips++; if(VB) printf("    x1 %.3f l' %.3g half width %.3g: %s b1 %.4f m1 %.4f mu1 %.3f k %.4f j %.4f cone %d\n",x,lp,hv*THD,S.ok?"signs right":WHY,S.b1,S.m1,S.ok?S.mu1:0.0,S.kk,S.jj,(int)cone(S)); if(cone(S)){ ok=true; w=hv*THD*(1-1e-9); x1=x; break; } why=S.ok?"cone":WHY; } }
  Cnt K; bool g=ok; if(ok){ Par<W> P; St<W> y; Geo gg=geo(Box{r0,r1,0,0}); W r(gg.rm); r.c[1][0]=gg.hr; r.fin(); start(r,W(0.0),C,P,y); I e=range(P.eta,Sub{0,1,0,1}); double low=e.h+1e-9,top=ETAMAX-e.l+1e-9;
    double a=w; while(g&&a<low){ double b=std::min(4*a,low); g=cover(Box{r0,r1,-b,-a},C,DEPTH,K); a=b; } a=w; while(g&&a<top){ double b=std::min(4*a,top); g=cover(Box{r0,r1,a,b},C,DEPTH,K); a=b; } T.box+=K.box; }
  if(g){ double t=(double)(clock()-t0)/CLOCKS_PER_SEC; T.cells++; T.tmax=std::max(T.tmax,t); printf("CELL %.17g %.17g curve %.17g %.17g %.17g %.17g %.17g w %.17g x1 %.17g b1 %.6g m1 %.6g mu1 %.6g k %.6g j %.6g boxes %ld E %ld T %ld P %ld Y %ld F %ld %.2f s OK\n",r0,r1,C.rc,C.e[0],C.e[1],C.e[2],C.e[3],w,x1,S.b1,S.m1,S.mu1,S.kk,S.jj,K.box,K.cE,K.cT,K.cP,K.cY,K.cF,t); fflush(stdout); return true; }
  if(lev>=LEVMAX){ printf("OPEN %.17g %.17g %s %s\n",r0,r1,ok?"strip passed, outside open":"strip fails:",ok?"":why); fflush(stdout); return false; }
  if(VB) printf("  cell %.6f %.6f: %s %s, halved\n",r0,r1,ok?"outside of the strip not decided":"strip fails:",ok?"":why); bool p=cell(r0,C.rc,lev+1,T); return cell(C.rc,r1,lev+1,T)&&p; }
// state at zhat = z after as many steps as necessary (controls)
static bool runto(Run&R,double z,St<W>&Y){ for(int n=0;n<600;n++){ if(!R.prepare()) return false; double h=R.th*R.rho,l=(z-R.z)/R.unit; if(l<=h){ R.eval(l,Y); rescale(Y.v,1/R.unit); return true; } R.eval(h,Y); R.next(Y,h); } return false; }
// the enclosures after every step, and at x = x1 if x1 > 0
static int trace(char**v){ double a[9]; for(int i=0;i<9;i++) a[i]=strtod(v[i],0); int n=atoi(v[9]); double x1=strtod(v[10],0); Box b{a[0],a[1],a[2],a[3]}; Curve C{a[4],{a[5],a[6],a[7],a[8]}}; Geo g=geo(b); printf("BOX %a %a %a %a curve %a %a %a %a %a\n",g.rm,g.hr,g.vm,g.hv,C.rc,C.e[0],C.e[1],C.e[2],C.e[3]);
  Run R(b,C); for(int k=0;k<n;k++){ if(!R.prepare()){ printf("STOP step %d: no radius found\n",k); break; } double h=R.th*R.rho; St<W> Y; R.eval(h,Y); if(!sane(Y)||(x1>0&&Y.v[0].c[0][0]>x1)) break; dump("STEP",h,R.unit,Y); R.next(Y,h); }
  if(x1>0){ DUMP=true; double lp; SC S=strip(b,C,x1,lp); printf("STRIP %s b1 %.6g m1 %.6g mu1 %.6g k %.6g j %.6g l' %.6g\n",S.ok?"signs right":WHY,S.b1,S.m1,S.mu1,S.kk,S.jj,lp); } return 0; }
static double value(const W&a,double x,double y){ double s=0,p=1; for(int i=0;i<=N0;i++){ double q=p; for(int j=0;j<=N1-i;j++){ s+=a.c[i][j]*q; q*=y; } p*=x; } return s; }
// base cells: 11.11 <= rho <= 25; end points are integers/100, so that neighbours have identical end points
static const double RHOMAX=25, RHOMIN=100.0/9;
 static std::vector<int> grid(){ std::vector<int> g; for(int i=1111;i<=2500;i++) g.push_back(i); return g; }
static int control(){ int bad=0,num=0; auto say=[&](const char*t,bool got,bool want){ printf("%-110s %s\n",t,got==want?"as it must be":"WRONG"); bad+=got!=want; num++; }; Cnt K; double lp; double e=1/1.36330187862793; auto at=[](double r,double e0){ return Curve{r,{e0,0,0,0}}; };
  auto pt=[&](double r,double a,double b,int depth){ return cover(Box{r,r,a,b},at(r,0),depth,K); }; auto st=[&](double r,double a,double b,double x){ double m=0.5*(a+b),h=0.5*(b-a)/THD; return strip(Box{r,r,-h,h},at(r,m),x,lp); };
  // rho = 1, r_h = 1: the hole has kappa = 1.36330187862793 (known number)
  SC S=st(1,e-1e-4,e+1e-4,2.75); say("strip around the hole of r_h = 1 passes with one set of constants",cone(S),true);
  say("a strip that is too wide is rejected",cone(st(1,e-0.05,e+0.05,2.75)),false);
  { SC V=S; V.kk=0.9; say("cone test: |g'| = 0.9 l' is rejected",cone(V),false); V=S; V.jj=0.6; say("cone test: |beta'| = 0.6 l' is rejected",cone(V),false); V=S; V.b1=0.5; say("cone test: |beta| = 0.5 is rejected",cone(V),false); V=S; V.mu1=4; say("cone test: r^2 = 4 f is rejected",cone(V),false); }
  say("the box of the hole itself is not declared non-flat",pt(1,e-1e-6,e+1e-6,6),false); say("a box beside the hole is declared non-flat (kappa smaller)",pt(1,e+1e-3,e+2e-3,12),true); say("a box beside the hole is declared non-flat (kappa larger)",pt(1,e-2e-3,e-1e-3,12),true);
  // Schwarzschild at p*: rho = 1/p*^2 and kappa = 1, that is eta = 1/rho = p*^2 (0.76765705009205 <= p*^2 <= 0.76765705009215, Lemma 23 of the paper)
  double q=0.76765705009210,r=1/q; say("Schwarzschild at p* with its linear mode is not declared non-flat",pt(r,q-1e-6,q+1e-6,6),false);
  { bool any=false; for(double x:{2.75,3.0,3.25,3.5}) any=any||cone(st(r,q-1e-4,q+1e-4,x)); say("strip around Schwarzschild at p* passes (its linear mode is the only one there)",any,true); }
  say("Schwarzschild at m r_h = 1.1 p*: the linear perturbation is declared growing",pt(r/1.21,1.21*q-1e-4,1.21*q+1e-4,12),true); say("Schwarzschild at m r_h = 0.9 p*: the linear perturbation is declared growing",pt(r/0.81,0.81*q-1e-4,0.81*q+1e-4,12),true);
  // cells around the curve of the holes must not be declared non-flat, at m r_h = 0.6 and at m r_h = 0.3
  { Curve C=curve(2.76,2.78); say("a cell that contains the holes near m r_h = 0.6 is not declared non-flat",cover(Box{2.76,2.78,-1e-6,1e-6},C,2,K),false); C=curve(11.1,11.12); say("a cell that contains the holes near m r_h = 0.3 is not declared non-flat",cover(Box{11.1,11.12,-1e-8,1e-8},C,2,K),false);
    C=curve(17.99,18); say("a cell that contains the holes near m r_h = 0.236 is not declared non-flat",cover(Box{17.99,18,-1e-11,1e-11},C,2,K),false); C=curve(24.99,25); say("a cell that contains the holes near m r_h = 0.2 is not declared non-flat",cover(Box{24.99,25,-1e-13,1e-13},C,2,K),false); }
  { Run R(Box{1,1,0,0},at(1,1)); St<W> Y; Obs<W> o; bool ok=true; for(int n=0;n<4&&ok;n++){ ok=R.prepare(); if(!ok) break; double h=R.th*R.rho; R.eval(h,Y); if(n<3) R.next(Y,h); } say("kappa = 1: a radius is found at each of four steps next to the horizon",ok,true);
    // exact solution x = 1/(1-z), f = z, s = 1 (in the unit of zhat of the start): x f - x + 1 and s/unit - 1 are computed with their enclosures and must contain 0; no reference value is rounded
    if(ok){ obs(Y,R.P,o); Sub all{0,1,0,1}; W id=o.x*o.f-o.x+W(1.0); I a=range(id,all),b=range((1/R.unit)*o.s-W(1.0),all),c=range(id+(1e-15)*o.x,all); double w=std::max(a.h-a.l,b.h-b.l); printf("  kappa = 1 at x = %.6f: x f - x + 1 in [%.2e, %.2e], s - 1 in [%.2e, %.2e]\n",o.x.c[0][0],a.l,a.h,b.l,b.h);
      say("kappa = 1: the enclosures contain f = 1 - 1/x and s = 1, and are narrower than 1e-4",a.l<=0&&a.h>=0&&b.l<=0&&b.h>=0&&w<1e-4,true); say("kappa = 1: f = 1 - 1/x - 1e-15 is recognized as wrong",c.l<=0&&c.h>=0,false); } }
  // enclosures with parameters contain the solutions of points of the box, after one and after many steps; a wrong parameter value is recognized
  { bool in=true,off=true; double worst=0; struct{ double r,dr,e,sl,dv,z; } T[4]={{1,0.1,0.7,0.1,0.05,0.12},{1,0.05,0.75,0.1,0.02,0.6},{6,0.03,1.4,0.14,0.01,1.0},{11.11,0.01,1.8251,0.0245,1e-5,20}};
    for(auto&t:T){ Curve C{t.r,{t.e,t.sl,0,0}}; Run R(Box{t.r-t.dr,t.r+t.dr,-t.dv,t.dv},C); St<W> Y,Z; bool k=runto(R,t.z,Y); double pts[4][2]={{-1,-1},{0.3,-0.7},{1,1},{-0.5,0.9}}; for(auto&p:pts){ double rr=t.r+t.dr*p[0],vv=t.dv*p[1]; Run Q(Box{rr,rr,vv,vv},C); k=k&&runto(Q,t.z,Z); bool one=false; for(int i=0;i<7;i++){ double b=Y.v[i].err()+Z.v[i].err()+1e-12*Y.v[i].n, d=std::fabs(value(Y.v[i],p[0],p[1])-Z.v[i].c[0][0]); in=in&&d<=b&&b<1e-3*Y.v[i].n; if(getenv("VB")) printf("  box %.2f z %.3g: unknown %d value %.6g difference %.1e bound %.1e\n",t.r,t.z,i,Z.v[i].c[0][0],d,b); worst=std::max(worst,b/Y.v[i].n); if(std::fabs(value(Y.v[i],p[0],0.8*p[1])-Z.v[i].c[0][0])>b) one=true; } off=off&&one; } in=in&&k; }
    printf("  largest relative error bound in this test %.2e\n",worst); say("boxes with parameters contain the solutions of points inside them (4 boxes, 4 points each)",in,true); say("the same with a wrong parameter value is recognized as wrong",off,true); }
  printf("RESULT %s (%d controls, %d wrong)\n",bad?"CONTROLS OPEN":"CONTROLS PASSED",num,bad); return bad!=0; }
int main(int c,char**v){ setvbuf(stdout,0,_IOLBF,0); if(c<2){ printf("RESULT no command: control | cell r0 r1 | all part parts\n"); return 2; } if(getenv("VB")) VB=atoi(getenv("VB")); 
  if(!strcmp(v[1],"control")) return control();
  if(!strcmp(v[1],"cell")&&c==4){ Tot T; bool k=cell(atof(v[2]),atof(v[3]),0,T); printf("RESULT cell %s %s %s (%d pieces, boxes %ld, strips tried %ld, %.1f s)\n",v[2],v[3],k?"CERTIFIED":"NOT CERTIFIED",T.cells,T.box,T.strips,(double)clock()/CLOCKS_PER_SEC); return k?0:1; }
  if(!strcmp(v[1],"all")&&c==4){ std::vector<int> g=grid(); int p=atoi(v[2]),P=atoi(v[3]),n=0,open=0; Tot T; bool covered=g[0]/100.0<=RHOMIN*(1-1e-12)&&g.back()/100.0>=RHOMAX; for(size_t i=0;i+1<g.size();i++) if((int)i%P==p){ n++; open+=!cell(g[i]/100.0,g[i+1]/100.0,0,T); }
    bool ok=covered&&n>0&&open==0&&p>=0&&p<P; printf("RESULT part %d of %d %s (%d of %d base cells here, %d open; %d pieces, boxes %ld, slowest piece %.1f s, total %.0f s)\n",p,P,ok?"ALL CERTIFIED":"NOT CERTIFIED",n,(int)g.size()-1,open,T.cells,T.box,T.tmax,(double)clock()/CLOCKS_PER_SEC); return ok?0:1; }
  if(!strcmp(v[1],"trace")&&c==13) return trace(v+2);
  printf("RESULT unknown command\n"); return 2; }
