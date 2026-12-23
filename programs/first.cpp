// First certificate: h(a1..a4,A,B) > 0 on a compact set. Self-contained C++17, no libraries. (The second one, second.cpp, is independent of this file.)
// h = sum over n in {-1,0,1}^4 of c(n) exp(-n^T G n), c = prod(1 if n_i=0 else -1/2), G_ij = a_i a_j rho_ij, rho_ii = 1,
// rho_12=rho_34=-cos A, rho_13=rho_24=-cos B, rho_14=rho_23=cos(A+B).  Set: a1>=a2>=a3>=a4>=0, a3<=4, a2<=a3+a4+4.5, a1<=a2+a3+a4+8, A,B>=0, A+B<=pi.
// Method: interval second-order Taylor form on boxes with adaptive bisection. Four forms: h itself, h/a4^2, h/(a3 a4)^2, h/(a1 a2 a3 a4)^2. Each of them is
// valid on every box; they differ only in how good the bound is. On a box the form that was used on the box above is tried first, then the others; one positive
// lower bound is enough. If there is none, the box is cut in the direction that is worst for the form with the largest ratio (lower bound)/(value at the centre).
// Rounding: IEEE double, every operation is widened by at least one unit in the last place; exp has relative and sin, cos have absolute error < 1e-15
// (an assumption on the C library, documented errors are smaller); (1-exp(-t))/t with derivatives is taken with 1e-13; cosh, sinh, sqrt and the 70-term series are taken with relative error 3e-14 and are
// used only for arguments u <= 1e4 (measured there: < 1e-14). Do not compile with -ffast-math.
// Build: g++ -O3 -march=native -std=c++17 first.cpp -o first     Use: ./first MODE PART PARTS SECONDS     MODE: 0 = main, 1 = three charges (index 1 removed),
// 2 = control that must fail (cosines times 1.25), 3 = size estimate (PART = start box, PARTS = 1; PART = -1: all), 5 = two-variable lemma, 8 = print boxes with
// their bounds for check_points.py, 9 = self test. PARTS = number of start boxes (10426 in mode 0) makes every start box a part of its own.
// Every call prints one line that starts with LINE and has exit code 0 only if its status is CERTIFIED (mode 2: only if it is FAILED, as it must).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <chrono>
using namespace std;
struct I{double lo,hi;};
static bool BAD=false; // set when a number leaves the finite range: the box is then only split, never accepted
static inline double dn(double x){return x-fabs(x)*2.3e-16-1e-300;} static inline double up(double x){return x+fabs(x)*2.3e-16+1e-300;}
static inline I operator+(I a,I b){return{dn(a.lo+b.lo),up(a.hi+b.hi)};} static inline I operator-(I a){return{-a.hi,-a.lo};} static inline I operator-(I a,I b){return{dn(a.lo-b.hi),up(a.hi-b.lo)};}
static inline I operator*(I a,I b){double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;if(!isfinite(p+q+r+s))BAD=true;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I scal(double c,I a){return c>=0?I{dn(c*a.lo),up(c*a.hi)}:I{dn(c*a.hi),up(c*a.lo)};}
static inline I sq(I a){double p=a.lo*a.lo,q=a.hi*a.hi;double m=(a.lo<=0&&a.hi>=0)?0:min(p,q);return{max(0.,dn(m)),up(max(p,q))};}
static inline I wid(double l,double h,double e){return{l-fabs(l)*e-1e-300,h+fabs(h)*e+1e-300};}
static inline double mag(I a){return max(fabs(a.lo),fabs(a.hi));}
static I iexp(I x){if(!(x.hi<700))BAD=true;return wid(exp(x.lo),exp(x.hi),1e-15);}
static const double PI=3.14159265358979323846;
static I icos(I x){ // valid for -1 <= x.lo, x.hi <= 7
  double c=cos(x.lo),d=cos(x.hi);I r={min(c,d)-1e-15,max(c,d)+1e-15};auto has=[&](double p){return x.lo<=p+1e-14&&x.hi>=p-1e-14;};
  if(has(PI))r.lo=-1;if(has(0)||has(2*PI))r.hi=1;return r;}
static I isin(I x){double c=sin(x.lo),d=sin(x.hi);I r={min(c,d)-1e-15,max(c,d)+1e-15};auto has=[&](double p){return x.lo<=p+1e-14&&x.hi>=p-1e-14;};
  if(has(1.5*PI)||has(-.5*PI))r.lo=-1;if(has(.5*PI))r.hi=1;return r;}
static int O=2; // jet order in use (1 at the centre, 2 on the box)
static int IX[6][6];
struct J{I v,g[6],h[21];};
static J cst(double c){J r;r.v={c,c};for(auto&x:r.g)x={0,0};for(auto&x:r.h)x={0,0};return r;}
static inline J operator+(const J&a,const J&b){J r;r.v=a.v+b.v;for(int i=0;i<6;i++)r.g[i]=a.g[i]+b.g[i];if(O==2)for(int i=0;i<21;i++)r.h[i]=a.h[i]+b.h[i];return r;}
static inline J operator-(const J&a,const J&b){J r;r.v=a.v-b.v;for(int i=0;i<6;i++)r.g[i]=a.g[i]-b.g[i];if(O==2)for(int i=0;i<21;i++)r.h[i]=a.h[i]-b.h[i];return r;}
static inline J operator*(double c,const J&a){J r;r.v=scal(c,a.v);for(int i=0;i<6;i++)r.g[i]=scal(c,a.g[i]);if(O==2)for(int i=0;i<21;i++)r.h[i]=scal(c,a.h[i]);return r;}
static inline J operator*(const J&a,const J&b){J r;r.v=a.v*b.v;for(int i=0;i<6;i++)r.g[i]=a.g[i]*b.v+a.v*b.g[i];
  if(O==2){int k=0;for(int i=0;i<6;i++)for(int j=i;j<6;j++,k++)r.h[k]=a.h[k]*b.v+a.v*b.h[k]+a.g[i]*b.g[j]+a.g[j]*b.g[i];}return r;}
static inline J comp(const J&a,I f,I f1,I f2){J r;r.v=f;for(int i=0;i<6;i++)r.g[i]=f1*a.g[i];if(O==2){int k=0;for(int i=0;i<6;i++)for(int j=i;j<6;j++,k++)r.h[k]=f1*a.h[k]+f2*(i==j?sq(a.g[i]):a.g[i]*a.g[j]);}return r;}
static inline J sqr(const J&a){return comp(a,sq(a.v),scal(2,a.v),{2,2});}
static inline J ex(const J&a){I e=iexp(a.v);return comp(a,e,e,e);}                 // exp
static inline J exm(const J&a){return ex(-1.*a);}
// positive series f(u)=sum c_m u^m with derivatives; all increasing on u>=0
static const int M=70; static double cC[M+3],cS[M+3],cK[M+3]; // cosh sqrt u ; sinh sqrt u/sqrt u ; 2(cosh sqrt u -1)/u
static void ser(const double*c,double u,double&f,double&f1,double&f2){f=f1=f2=0;for(int m=M;m>=0;m--){f=f*u+c[m];f1=f1*u+(m+1)*c[m+1];f2=f2*u+(m+1.)*(m+2.)*c[m+2];}}
static void fcl(const double*c,double u,double&f,double&f1,double&f2){ // closed forms for u>=100
  double z=sqrt(u),C=cosh(z),S=sinh(z),c1=S/(2*z),c2=(z*C-S)/(4*z*z*z);
  if(c==cC){f=C;f1=c1;f2=c2;}else if(c==cS){f=S/z;f1=2*c2;f2=((u+3)*S-3*z*C)/(4*u*u*z);}else{f=2*(C-1)/u;f1=2*(c1/u-(C-1)/(u*u));f2=2*(c2/u-2*c1/(u*u)+2*(C-1)/(u*u*u));}}
static void fev(const double*c,double u,double&f,double&f1,double&f2){if(u<100)ser(c,u,f,f1,f2);else fcl(c,u,f,f1,f2);}
static J fser(const double*c,const J&u){double l=max(0.,u.v.lo),h=u.v.hi;if(!(h<=1e4)){BAD=true;J r=cst(0);I w={-INFINITY,INFINITY};r.v=w;for(auto&x:r.g)x=w;for(auto&x:r.h)x=w;return r;}
  double a,b,d,A,B,D;fev(c,l,a,b,d);if(h==l){A=a;B=b;D=d;}else fev(c,h,A,B,D);return comp(u,wid(a,A,3e-14),wid(b,B,3e-14),wid(d,D,3e-14));}
static void pf(double t,double&p,double&q,double&s){ // p=(1-e^-t)/t, q=-p', s=p''
  double e=exp(-t);if(t>1.5){p=(1-e)/t;q=(1-e*(1+t))/(t*t);s=(2-e*(t*t+2*t+2))/(t*t*t);return;}
  p=q=s=0;double x=1;for(int m=0;m<30;m++){p+=x/(m+1);q+=x/((m+1.)*(m+2));s+=2*x/((m+1.)*(m+2)*(m+3));x*=t/(m+1);}p*=e;q*=e;s*=e;} // x = t^m/m!
static J pj(const J&t){double l=max(0.,t.v.lo),h=t.v.hi,p,q,s,P,Q,S;pf(l,p,q,s);pf(h,P,Q,S);I d=wid(Q,q,1e-13);return comp(t,wid(P,p,1e-13),-d,wid(S,s,1e-13));}
static const int E1[6]={0,0,0,1,1,2},E2[6]={1,2,3,2,3,3}; static int ED[4][4];
static bool drop1=false; static double fac=1;
struct Ctx{J a[4],T[4],rho[6];J&r(int i,int j){return rho[ED[i][j]];}};
static void setup(const I*b,Ctx&c){for(int i=0;i<4;i++){J x=cst(0);x.v=b[i];x.g[i]={1,1};c.a[i]=x;c.T[i]=sqr(x);}
  J A=cst(0),B=cst(0);A.v=b[4];A.g[4]={1,1};B.v=b[5];B.g[5]={1,1};J S=A+B;auto co=[&](const J&x,double s){I k=icos(x.v),n=isin(x.v);return comp(x,scal(s,k),scal(-s,n),scal(-s,k));};
  J ra=co(A,-fac),rb=co(B,-fac),rc=co(S,fac);c.rho[0]=c.rho[5]=ra;c.rho[1]=c.rho[4]=rb;c.rho[2]=c.rho[3]=rc;}
static void psi(double m,double&f,double&f1){if(m>=0){f=exp(-m);f1=-f;}else if(m>=-1){f=1-m-m*m/2;f1=-1-m;}else{f=1.5;f1=0;}}
static J low(const J&m){double a=m.v.lo,b=m.v.hi,f,g,F,G;psi(a,f,g);psi(b,F,G);I d1={min(g,G),max(g,G)};if(a<=0&&b>=0)d1.lo=-1;d1=wid(d1.lo,d1.hi,1e-15);
  I d2;d2.lo=b>=0?(a<=0?-1:exp(-b)):(b<=-1?0:-1);d2.hi=b>=0?exp(-max(a,0.)):0;if(a<=-1)d2.hi=max(d2.hi,0.);d2=wid(d2.lo,d2.hi,1e-15);return comp(m,wid(F,f,1e-15),d1,d2);}
static bool EXACT=false;
// centred refinement: the same quantity is first evaluated at the centre (O=1, recorded), then on the box (O=2) and intersected with its Taylor forms
static J REC[400];static int nr;static double RR[6];
static inline I cap(I a,double c,double lo,double hi,double e){(void)c;double l=dn(lo-e),h=up(hi+e);return{max(a.lo,l),min(a.hi,h)};}
static J ref(J x){if(O==1){REC[nr++]=x;return x;}const J&c=REC[nr++];double t1=0,t2=0;
  for(int i=0;i<6;i++){double t=0;for(int j=0;j<6;j++)t+=RR[j]*mag(x.h[IX[i][j]]);t*=1+1e-14;x.g[i]=cap(x.g[i],0,c.g[i].lo,c.g[i].hi,t);t1+=RR[i]*mag(c.g[i]);t2+=.5*RR[i]*t;}
  x.v=cap(x.v,0,c.v.lo,c.v.hi,(t1+t2)*(1+1e-14));return x;}
static J TT[3][45];static double LB[45];static int nt; // terms of the current form; LB = extra zero-order lower bound of a term
static void term(const J&x,double lb=-INFINITY){TT[O][nt]=x;LB[nt]=lb;nt++;}
static J total(){J r=TT[O][0];for(int i=1;i<nt;i++)r=r+TT[O][i];return r;}
static J f2(Ctx&c){ // h (four-charge terms exp(-m) replaced by the smaller 7.389 psi(m+2): 7.389 < e^2 and psi(x) <= exp(-x))
  J G[6];for(int e=0;e<6;e++)G[e]=2.*(c.a[E1[e]]*c.a[E2[e]]*c.rho[e]);term(cst(1));
  for(int k=1;k<81;k++){int n[4],x=k,nz=0,f=0;for(int i=0;i<4;i++){n[i]=x%3;x/=3;if(n[i]==2)n[i]=-1;if(n[i]){nz++;if(!f)f=n[i];}}if(f<0)continue;if(drop1&&n[0])continue;
    J m=cst(0);for(int i=0;i<4;i++)if(n[i])m=m+c.T[i];for(int e=0;e<6;e++){int q=n[E1[e]]*n[E2[e]];if(q>0)m=m+G[e];if(q<0)m=m-G[e];}
    m=ref(m);term((2*pow(-.5,nz))*(nz==4&&!EXACT?7.389*low(m+cst(2)):exm(m)),nz==4?0:-INFINITY);}return total();}
static J f4(Ctx&c){ // h/T4
  J G[6];for(int e=0;e<6;e++)G[e]=2.*(c.a[E1[e]]*c.a[E2[e]]*c.rho[e]);J y[3];for(int i=0;i<3;i++)y[i]=c.a[i]*c.r(i,3);J w=exm(c.T[3]),p=pj(c.T[3]);term(p);
  for(int k=1;k<27;k++){int n[3],x=k,nz=0,f=0;for(int i=0;i<3;i++){n[i]=x%3;x/=3;if(n[i]==2)n[i]=-1;if(n[i]){nz++;if(!f)f=n[i];}}if(f<0)continue;if(drop1&&n[0])continue;
    J m=cst(0),Y=cst(0);for(int i=0;i<3;i++)if(n[i]){m=m+c.T[i];Y=n[i]>0?Y+y[i]:Y-y[i];}
    for(int e=0;e<6;e++)if(E2[e]<3){int q=n[E1[e]]*n[E2[e]];if(q>0)m=m+G[e];if(q<0)m=m-G[e];}
    m=ref(m);Y=ref(Y);J Y2=sqr(Y),E=exm(m);J in=ref(w*Y2);J q=(2*pow(-.5,nz))*(E*(p-2.*(in*fser(cK,4.*(c.T[3]*Y2)))));J qb=(2*pow(-.5,nz))*(E*p);term(q,nz==3?qb.v.lo:-INFINITY);}return total();}
static J f34(Ctx&c){ // h/(T3 T4)
  J z=4.*(c.T[2]*c.T[3]*sqr(c.rho[5]));J k34=2.*(sqr(c.rho[5])*fser(cK,z)),s34=2.*(c.rho[5]*fser(cS,z));J w3=exm(c.T[2]),w4=exm(c.T[3]),p3=pj(c.T[2]),p4=pj(c.T[3]),w=w3*w4;
  term(p3*p4+w*k34);J G=2.*(c.a[0]*c.a[1]*c.rho[0]);J R1=c.a[0]*c.r(0,2),R2=c.a[1]*c.r(1,2),S1=c.a[0]*c.r(0,3),S2=c.a[1]*c.r(1,3);
  for(int t=0;t<4;t++){if(drop1&&t!=1)continue;J m,R,S;double q;if(t==0){m=c.T[0];R=R1;S=S1;q=-1;}else if(t==1){m=c.T[1];R=R2;S=S2;q=-1;}else if(t==2){m=c.T[0]+c.T[1]+G;R=R1+R2;S=S1+S2;q=.5;}else{m=c.T[0]+c.T[1]-G;R=R1-R2;S=S1-S2;q=.5;}
    m=ref(m);R=ref(R);S=ref(S);J R_=sqr(R),S_=sqr(S),u=4.*(c.T[2]*R_),v=4.*(c.T[3]*S_);
    J in=(p3-2.*(w3*R_*fser(cK,u)))*(p4-2.*(w4*S_*fser(cK,v)))+w*(k34*fser(cC,u)*fser(cC,v)-4.*(s34*(R*S)*fser(cS,u)*fser(cS,v)));
    term(q*(exm(m)*in));}return total();}
static J f1(Ctx&c){ // h/(T1 T2 T3 T4)   (index 1 removed: h/(T2 T3 T4))
  J k[6],s[6],C[6],w[4],p[4];for(int e=0;e<6;e++){J r2=sqr(c.rho[e]),z=4.*(c.T[E1[e]]*c.T[E2[e]]*r2);k[e]=2.*(r2*fser(cK,z));s[e]=2.*(c.rho[e]*fser(cS,z));C[e]=fser(cC,z);}
  for(int i=0;i<4;i++){w[i]=exm(c.T[i]);p[i]=pj(c.T[i]);}
  auto tri=[&](int i,int j,int l){J&a=k[ED[i][j]],&b=k[ED[i][l]],&d=k[ED[j][l]];return c.T[i]*(a*b)+c.T[j]*(a*d)+c.T[l]*(b*d)+(c.T[i]*c.T[j]*c.T[l])*(a*b*d)-s[ED[i][j]]*s[ED[i][l]]*s[ED[j][l]];};
  if(drop1)return p[1]*p[2]*p[3]+w[1]*w[2]*k[3]*p[3]+w[1]*w[3]*k[4]*p[2]+w[2]*w[3]*k[5]*p[1]-w[1]*w[2]*w[3]*tri(1,2,3);
  J r=p[0]*p[1]*p[2]*p[3];for(int e=0;e<6;e++){int i=E1[e],j=E2[e],o[2],q=0;for(int l=0;l<4;l++)if(l!=i&&l!=j)o[q++]=l;r=r+w[i]*w[j]*k[e]*(p[o[0]]*p[o[1]]);}
  J cov=cst(0);
  for(int l=0;l<4;l++){int o[3],q=0;for(int i=0;i<4;i++)if(i!=l)o[q++]=i;r=r-(w[o[0]]*w[o[1]]*w[o[2]])*tri(o[0],o[1],o[2])*p[l];
    J sg=s[ED[o[0]][o[1]]]*s[ED[o[0]][o[2]]]*s[ED[o[1]][o[2]]];J x[3];for(int i=0;i<3;i++)x[i]=c.T[o[i]]*k[ED[o[i]][l]];
    cov=cov-sg*(x[0]+x[1]+x[2]+c.T[l]*(x[0]*x[1]+x[0]*x[2]+x[1]*x[2])+sqr(c.T[l])*(x[0]*x[1]*x[2]));}
  for(int e=0;e<3;e++){int f=5-e;J q=C[e]*C[f];for(int t=0;t<6;t++)if(t!=e&&t!=f)q=q*s[t];cov=cov+q;}  // 4-cycles: complement of a perfect matching {e,5-e}
  for(int m=0;m<64;m++){int d[4]={0,0,0,0};for(int e=0;e<6;e++)if(m>>e&1){d[E1[e]]++;d[E2[e]]++;}if(!d[0]||!d[1]||!d[2]||!d[3])continue;J q=cst(1);bool f=true;
    auto mu=[&](const J&x){if(f){q=x;f=false;}else q=q*x;};for(int e=0;e<6;e++)if(m>>e&1)mu(k[e]);for(int i=0;i<4;i++)for(int t=1;t<d[i];t++)mu(c.T[i]);cov=cov+q;}
  return r+(w[0]*w[1]*w[2]*w[3])*cov;}
static double thr=0.9;
static int form(const double*c){return c[3]>=thr?2:c[2]>=thr?4:c[1]>=thr?34:1;}
static J F(int k,const I*b){nr=0;nt=0;Ctx c;setup(b,c);if(k==2)return f2(c);if(k==4)return f4(c);if(k==34)return f34(c);term(f1(c));return total();}
struct Box{double l[6],h[6];int k=0;}; // k: form used on the box above, 0 = none
static double need=0; static long cnt[4],leaves,fails;
// lower bound on the box; returns split index in s
static double bound1(const Box&x,int k,int&s,double&val){I b[6],m[6];double c[6],r[6];for(int i=0;i<6;i++){c[i]=.5*(x.l[i]+x.h[i]);r[i]=up(max(x.h[i]-c[i],c[i]-x.l[i]));b[i]={x.l[i],x.h[i]};m[i]={c[i],c[i]};}
  for(int i=0;i<6;i++)RR[i]=r[i];BAD=false;O=1;J f=F(k,m);val=BAD||!isfinite(f.v.hi)?INFINITY:f.v.hi;O=2;J g=F(k,b);double w[6]={0,0,0,0,0,0},best=-1e300;s=0;
  for(int t=0;t<2;t++){J x1=cst(0),x2=cst(0);double z=0,ww[6]={0,0,0,0,0,0};
    for(int n=0;n<nt;n++){const J&a1=TT[1][n],&a2=TT[2][n];bool zero=false;double lo0=0;
      if(t==1){double u[6],e=0;for(int i=0;i<6;i++){double q=r[i]*mag(a1.g[i]);for(int j=0;j<6;j++)q+=.5*r[i]*r[j]*mag(a2.h[IX[i][j]]);u[i]=q;e+=q;}lo0=max(a2.v.lo,LB[n]);
        if(!(lo0<=a1.v.lo-e*(1+1e-14))){zero=true;double loss=max(0.,a1.v.hi-lo0);if(e>0&&isfinite(e))for(int i=0;i<6;i++)ww[i]+=loss*u[i]/e;}}
      if(zero)z=dn(z+lo0);else{O=1;x1=x1+a1;O=2;x2=x2+a2;}}
    double e1=0,e2=0;for(int i=0;i<6;i++){double q=r[i]*mag(x1.g[i]),u=0;for(int j=0;j<6;j++)u+=.5*r[i]*r[j]*mag(x2.h[IX[i][j]]);ww[i]+=q+u;e1+=q;e2+=u;}
    double lb=dn(dn(x1.v.lo+z)-(e1+e2)*(1+1e-14));if(!isfinite(lb))lb=-1e300;if(t==0)lb=max(lb,g.v.lo);if(t==0||lb>best){best=max(best,lb);for(int i=0;i<6;i++)w[i]=ww[i];}}
  double z0=-1;for(int i=0;i<6;i++){double z=isfinite(w[i])&&!BAD?w[i]:r[i];if(drop1&&i==0)z=-1;if(z>z0){z0=z;s=i;}}
  if(BAD||!isfinite(best)){best=-1e300;}
  return best;}
// Tries the forms one after the other. Returns the lower bound of the form k that is chosen; v0 = upper bound of the value at the centre in the standard form(c),
// used only for the message FAILED. The conditions on c only save time: a form that can hardly succeed is not tried.
static long evals=0;
static double bound(const Box&x,int&s,double&v0,int&k){double c[6];for(int i=0;i<6;i++)c[i]=.5*(x.l[i]+x.h[i]);const int k0=form(c),L[6]={x.k?x.k:k0,k0,1,34,4,2};double best=-1e301,sc=-1e301;v0=INFINITY;k=k0;s=0;
  for(int q=0;q<6;q++){int f=L[q];bool old=false;for(int t=0;t<q;t++)if(L[t]==f)old=true;if(old)continue;if(q>1&&(f==1?c[1]>1.5:f==34?c[1]<.15:f==4?c[2]<.2:c[3]<.25))continue;
    int d;double v;evals++;double lb=bound1(x,f,d,v),z=v>0&&isfinite(v)?lb/v:-1e300;if(f==k0)v0=v;if(lb>need){s=d;k=f;return lb;}if(z>sc){sc=z;s=d;k=f;best=lb;}}
  return best;}
static bool outside(const Box&x){for(int i=drop1?1:0;i<3;i++)if(x.h[i]<x.l[i+1])return true;if(x.l[1]>=x.h[2]+x.h[3]+4.5)return true;if(!drop1&&x.l[0]>=x.h[1]+x.h[2]+x.h[3]+8.)return true;if(x.l[4]+x.l[5]>3.1416)return true;return false;}
// start boxes: a grid; boxes at a1 = a2 = 0 with a3, a4 <= 1 (the ones with the longest computation) are cut into 64; deterministic shuffle so that parts are comparable
static vector<Box> start(){double W[6]={drop1?30.:5.,2.5,.5,.5,PI/4+1e-6,PI/4+1e-6};int N[6]={drop1?1:6,5,8,8,4,4};long tot=1;for(int i=0;i<6;i++)tot*=N[i];vector<Box> v;
  for(long k=0;k<tot;k++){long x=k;Box b;for(int i=0;i<6;i++){int j=x%N[i];x/=N[i];b.l[i]=j*W[i];b.h[i]=(j+1)*W[i];}if(outside(b))continue;if(drop1||b.l[0]>0||b.l[1]>0||b.h[2]>1||b.h[3]>1){v.push_back(b);continue;}
    for(int q=0;q<64;q++){Box y=b;for(int i=0;i<6;i++){double m=.5*(b.l[i]+b.h[i]);if(q>>i&1)y.l[i]=m;else y.h[i]=m;}if(!outside(y))v.push_back(y);}}
  unsigned long s=12345;for(size_t i=v.size()-1;i>0;i--){s=s*6364136223846793005UL+1442695040888963407UL;swap(v[i],v[(s>>33)%(i+1)]);}return v;}
// the centre of a box as a box of width 0; a box whose centre is not in the set is never called a failure, it is cut again
static Box centre(const Box&x){Box y;for(int i=0;i<6;i++)y.l[i]=y.h[i]=.5*(x.l[i]+x.h[i]);return y;}
int main(int ac,char**av){int mode=ac>1?atoi(av[1]):9;long part=ac>2?atol(av[2]):0,np=ac>3?atol(av[3]):1;double lim=ac>4?atof(av[4]):1.5;
  {int k=0;for(int i=0;i<6;i++)for(int j=i;j<6;j++,k++)IX[i][j]=IX[j][i]=k;} for(int e=0;e<6;e++)ED[E1[e]][E2[e]]=ED[E2[e]][E1[e]]=e;
  {long double f=1;vector<long double>F0(2*M+12);F0[0]=1;for(int i=1;i<2*M+12;i++)F0[i]=(f*=i);for(int m=0;m<M+3;m++){cC[m]=1/F0[2*m];cS[m]=1/F0[2*m+1];cK[m]=2/F0[2*m+2];}}
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  if(mode==9){EXACT=true; // self test: the four forms agree with h at points; the box enclosure contains sampled values; Str M^8 limit
    srand(1);auto R=[&](double a,double b){return a+(b-a)*(rand()/(RAND_MAX+1.));};double e=0;for(int t=0;t<300;t++){double a[6];for(int i=0;i<4;i++)a[i]=R(.35,1.6);a[4]=R(0,PI);a[5]=R(0,PI);I b[6];for(int i=0;i<6;i++)b[i]={a[i],a[i]};O=1;
      double h=F(2,b).v.lo,T=1;double v4=F(4,b).v.lo*a[3]*a[3],v34=F(34,b).v.lo*pow(a[2]*a[3],2),v1=F(1,b).v.lo*pow(a[0]*a[1]*a[2]*a[3],2);e=max(e,max(fabs(v4-h),max(fabs(v34-h),fabs(v1-h))));(void)T;}
    I z[6]={{0,0},{0,0},{0,0},{0,0},{PI/3,PI/3},{PI/3,PI/3}};O=2;J q=F(1,z);printf("forms agree within %.2e ; limit a->0 at equal angles %.12f (exact 15/4)\n",e,q.v.lo);
    EXACT=false;long bad=0;for(int t=0;t<200;t++){Box x;for(int i=0;i<6;i++){double c=i<4?R(0,2):R(0,3);x.l[i]=c;x.h[i]=c+R(0,.1);}for(int k:{2,4,34,1}){int s;double v,lb=bound1(x,k,s,v);
      for(int u=0;u<20;u++){I b[6];for(int i=0;i<6;i++){double y=R(x.l[i],x.h[i]);b[i]={y,y};}O=1;if(F(k,b).v.hi<lb)bad++;}}}printf("lower bound violated at %ld of 16000 sampled points\n",bad);
    // second test: boxes from the whole domain, bound compared with a direct sum of the 81 exponentials written separately
    long bd=0,nn=0,pos=0;for(int t=0;t<6000;t++){double c[6];const int kk[4]={2,4,34,1};c[3]=R(0,4)*R(0,1);c[2]=c[3]+R(0,4-c[3])*R(0,1);c[1]=c[2]+R(0,c[3]+4.5);c[0]=c[1]+R(0,c[2]+c[3]+8)*R(0,1);c[4]=R(0,PI);c[5]=R(0,PI-c[4]);double wd=pow(10,R(-2.5,0));
      Box x;for(int i=0;i<6;i++){x.l[i]=max(0.,c[i]-R(0,wd)*(i<4?1:.5));x.h[i]=c[i]+R(0,wd)*(i<4?1:.5);}int s,k=kk[t%4];double v,lb=bound1(x,k,s,v);if(lb>0)pos++;
      for(int u=0;u<12;u++){double p[6];for(int i=0;i<6;i++)p[i]=u<4?(rand()&1?x.l[i]:x.h[i]):R(x.l[i],x.h[i]);double q[4][4],co[3]={-cos(p[4]),-cos(p[5]),cos(p[4]+p[5])};for(int i=0;i<4;i++)for(int j=0;j<4;j++)q[i][j]=p[i]*p[j]*(i==j?1:i+j==1||i+j==5?co[0]:i+j==2||i+j==4?co[1]:co[2]);
        double h=0,ab=0;for(int n0=-1;n0<2;n0++)for(int n1=-1;n1<2;n1++)for(int n2=-1;n2<2;n2++)for(int n3=-1;n3<2;n3++){int n[4]={n0,n1,n2,n3};double e=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++)e+=n[i]*n[j]*q[i][j];double w=1;for(int i=0;i<4;i++)if(n[i])w*=-.5;h+=w*exp(-e);ab+=fabs(w)*exp(-e);}
        double T=1;if(k!=2)T*=p[3]*p[3];if(k==34||k==1)T*=p[2]*p[2];if(k==1)T*=pow(p[0]*p[1],2);if(!isfinite(h)||T==0)continue;nn++;if(lb*T>h+1e-14*(1+ab))bd++;}}
    printf("second test: %ld of %ld points below the bound (must be 0); %ld of 6000 boxes had a positive bound\n",bd,nn,pos);bool ok=!bad&&!bd&&e<1e-6&&fabs(q.v.lo-3.75)<1e-9&&pos>0;long out_=0,in=0;for(int d=0;d<2;d++){drop1=d;vector<Box> V=start();for(int t=0;t<4000;t++){double p[6],g=pow(R(0,1),3);p[3]=R(0,4)*g;p[2]=p[3]+R(0,4-p[3])*g;p[1]=p[2]+R(0,p[3]+4.5)*g;p[0]=p[1]+R(0,p[2]+p[3]+8)*g;p[4]=R(0,PI);p[5]=R(0,PI-p[4]);
      bool f=false;for(const Box&x:V){f=true;for(int i=d;i<6;i++)f=f&&x.l[i]<=p[i]&&p[i]<=x.h[i];if(f)break;}(f?in:out_)++;}}drop1=false;printf("start boxes: %ld points of the set are covered, %ld are not (must be 0)\n",in,out_);ok=ok&&!out_;
    printf("LINE mode=self part=0 of=1 boxes=0 status=%s\n",ok?"CERTIFIED":"FAILED");return ok?0:1;}
  if(mode==1){drop1=true;need=1e-3;} if(mode==2)fac=1.25;
  if(mode==5){ // F_b(x)=e^{-x^2}[(cosh 2bx-1)/(e^{b^2}-1)-1] < 1/2 on 0<=b<=2, 0<=x<=6 ; first part Phi_b(x) < 0.381 on 0<=b<=2, 2.6<=x<=6
    long n=0,bad=0;for(int t=0;t<2;t++){struct Q{double a,b,c,d;};vector<Q> st{{0,2,t?2.6:0,6}};while(!st.empty()){Q q=st.back();st.pop_back();n++;double p,u,v,P;pf(q.b*q.b,p,u,v);pf(q.a*q.a,P,u,v);
      // (e^{b^2}-1)/b^2 = p(b^2) e^{b^2} is increasing in b; numerator 2x^2 chc(4b^2x^2) increasing in b and x
      double lo=dn(P*exp(q.a*q.a)*(1-1e-13)),f,g,h;fev(cK,4*q.b*q.b*q.d*q.d,f,g,h);double num=2*q.d*q.d*f*(1+1e-13),eL=exp(-q.c*q.c)*(1+1e-15),eH=exp(-q.d*q.d)*(1-1e-15);bool ok=t?num/lo*eL<.381:num/lo*eL-eH<.5;
      if(ok)continue;if(q.b-q.a<1e-5){bad++;break;}double m=.5*(q.a+q.b),k=.5*(q.c+q.d);st.push_back({q.a,m,q.c,k});st.push_back({q.a,m,k,q.d});st.push_back({m,q.b,q.c,k});st.push_back({m,q.b,k,q.d});}}
    printf("LINE mode=lemma part=0 of=1 boxes=%ld status=%s\n",n,bad?"FAILED":"CERTIFIED");return bad?1:0;}
  vector<Box> init=start(),st;long idx=0,used=0;
  if(mode==2){double y[6]={12.5,3.75,2.25,.25,2.7489,.3927};for(size_t q=0;q<init.size();q++){bool in=true;for(int i=0;i<6;i++)in=in&&init[q].l[i]<y[i]&&y[i]<init[q].h[i];if(in)swap(init[0],init[q]);}} // control: the centre of this box is in the set and the changed function is about -1.06 there
  double mn=1e300;long nb=0;bool stop=false;
  if(mode==8){ // boxes from the descents of the size estimate, every form, printed with 17 digits: form, box, lower bound
    unsigned long r=4711+part;auto rnd=[&]{r=r*6364136223846793005UL+1442695040888963407UL;return r>>33;};const int kk[4]={2,4,34,1};for(int t=0;t<500;t++){Box x=init[rnd()%init.size()];int dep=rnd()%40;for(int q=0;q<dep;q++){int s,k;double v;bound(x,s,v,k);x.k=k;double m=.5*(x.l[s]+x.h[s]);if(rnd()&1)x.h[s]=m;else x.l[s]=m;}
      if(outside(x))continue;int s,k=kk[t%4];double v,lb=bound1(x,k,s,v);printf("BOX %d",k);for(int i=0;i<6;i++)printf(" %.17g %.17g",x.l[i],x.h[i]);printf(" %.17g\n",lb);}return 0;}
  if(mode==3){ // Knuth estimate of the size of the bisection tree by random descents (no certificate), for one start box or for all
    unsigned long r=777;auto rnd=[&]{r=r*6364136223846793005UL+1442695040888963407UL;return r>>33;};double S=0,S2=0;long n=0,ev=0;double by[4]={0,0,0,0},K=part<0?(double)init.size():1;
    while(el()<lim){Box x=init[part<0?rnd()%init.size():part%init.size()];double w=1,tot=0;for(;;){if(outside(x))break;int s,k;double v;ev++;double lb=bound(x,s,v,k);tot+=w;x.k=k;if(lb>need){by[k==2?0:k==4?1:k==34?2:3]+=w;break;}
        double m=.5*(x.l[s]+x.h[s]);if(rnd()&1)x.h[s]=m;else x.l[s]=m;w*=2;}n++;S+=tot;S2+=tot*tot;}
    double me=S/n,sd=sqrt(max(0.,S2/n-me*me)/n),t=el()/ev;printf("estimate for %s: %.3g boxes (statistical error %.2g, %ld descents), %.0f microseconds a box here, %.3g core hours; accepted by form h %.2g, h/T4 %.2g, h/T3T4 %.2g, h/T1..T4 %.2g\n",part<0?"all start boxes":"one start box",me*K,sd*K,n,t*1e6,me*K*t/3600,by[0]*K/n,by[1]*K/n,by[2]*K/n,by[3]*K/n);return 0;}
  for(size_t q=0;q<init.size()&&!stop;q++){if((long)(q%np)!=part)continue;idx++;st.assign(1,init[q]);
    while(!st.empty()){if((nb&255)==0&&el()>lim){stop=true;break;}Box x=st.back();st.pop_back();if(outside(x))continue;nb++;int s,k;double v;double lb=bound(x,s,v,k);x.k=k;
      if(lb>need){leaves++;mn=min(mn,lb);cnt[k==2?0:k==4?1:k==34?2:3]++;continue;}
      double w=0;for(int i=0;i<6;i++)if(!(drop1&&i==0))w=max(w,x.h[i]-x.l[i]);
      if(v<=need&&!outside(centre(x))){fails++;if(fails<4){printf("FAIL: value at the centre is at most %.4g, a1..a4 A B =",v);for(int i=0;i<6;i++)printf(" %.4f",.5*(x.l[i]+x.h[i]));printf("\n");}if(fails>=(mode==2?1:4)){stop=true;break;}continue;}
      if(w<1e-4){fails++;printf("FAIL: box too small\n");stop=true;break;}
      Box y=x;double m=.5*(x.l[s]+x.h[s]);x.h[s]=m;y.l[s]=m;st.push_back(x);st.push_back(y);}
    if(!stop)used++;}
  const char*res=stop?(fails?"FAILED":"INCOMPLETE"):(fails?"FAILED":"CERTIFIED");
  printf("LINE mode=%s part=%ld of=%ld starts=%zu mine=%ld finished=%ld boxes=%ld evaluations=%ld accepted=%ld (forms h %ld, h/T4 %ld, h/T3T4 %ld, h/T1T2T3T4 %ld) smallest=%.3g seconds=%.0f status=%s\n",
    mode==0?"main":mode==1?"three":"control",part,np,init.size(),idx,used,nb,evals,leaves,cnt[0],cnt[1],cnt[2],cnt[3],mn,el(),res);bool failed=!strcmp(res,"FAILED");return mode==2?(failed?0:1):(!strcmp(res,"CERTIFIED")?0:1);}
