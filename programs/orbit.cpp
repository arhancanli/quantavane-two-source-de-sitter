// usage: orbit TMAX AB|BQ [RADIUS_B [CONTROL]] ; last line RESULT ALL CHECKS PASSED (exit 0) or RESULT NOT VERIFIED (exit 1).
// CONTROL=1: one coefficient of the flow is changed by one part in 10^4; the checks must then fail (the start ball of B or the end).
// orbit.cpp : validated (interval) integration of the one-loop flow of projectable Horava gravity, t = -ln(lambda-1).
// chart 0: p=1/(lambda-1)=e^t, x=(u,v1,v2,v3);  chart 1: s=lambda-1=e^-t, x=(u,w1,w2,w3), w=s v. The charts agree at t=0.
// All arithmetic is outward rounded double interval arithmetic. Reads tables.txt (exact) and bases.txt (approximate, verified here).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std;
static const double EPS=2.3e-16,TINY=1e-300;
struct I{double a,b;I(){} I(double x):a(x),b(x){} I(double x,double y):a(x),b(y){}};
static inline I out(double a,double b){return I(a-(fabs(a)*EPS+TINY),b+(fabs(b)*EPS+TINY));}
static inline I operator+(I x,I y){return out(x.a+y.a,x.b+y.b);}
static inline I operator-(I x,I y){return out(x.a-y.b,x.b-y.a);}
static inline I operator-(I x){return I(-x.b,-x.a);}
static inline I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return out(min(min(p,q),min(r,s)),max(max(p,q),max(r,s)));}
static I inv(I x){if(x.a<=0&&x.b>=0){throw 1;}return out(1/x.b,1/x.a);}
static inline double mag(I x){return max(fabs(x.a),fabs(x.b));}
static inline double mid(I x){return 0.5*(x.a+x.b);} static inline double wid(I x){return x.b-x.a;}
static inline I hull(I x,I y){return I(min(x.a,y.a),max(x.b,y.b));}
static inline bool in(I x,I y){return x.a>y.a&&x.b<y.b;}
static I Iexp(double t){double e=exp(t);return I(e*(1-4e-15),e*(1+4e-15));}
// value (ND=0) or value with 4 derivatives (ND=4)
template<int ND>struct D{I v;I d[ND?ND:1];};
template<int ND>static inline void clr(D<ND>&r){r.v=I(0);for(int i=0;i<ND;i++)r.d[i]=I(0);}
template<int ND>static inline void fma_(D<ND>&r,const D<ND>&x,const D<ND>&y){r.v=r.v+x.v*y.v;for(int i=0;i<ND;i++)r.d[i]=r.d[i]+(x.v*y.d[i]+x.d[i]*y.v);}
template<int ND>static inline void fms(D<ND>&r,I c,const D<ND>&y){r.v=r.v+c*y.v;for(int i=0;i<ND;i++)r.d[i]=r.d[i]+c*y.d[i];}
static const int NO=12;                     // Taylor order used for the step; NO+1 is the remainder
struct Term{int o;double c;};
struct Mono{int e[3];vector<Term> k[10];};
static vector<Mono> TB[2][4];
template<int ND>struct S{D<ND> c[NO+2];};
template<int ND>static inline void conv(D<ND>&r,const S<ND>&a,const S<ND>&b,int j){for(int i=0;i<=j;i++)fma_(r,a.c[i],b.c[j-i]);}
// Taylor coefficients x[.].c[0..n] of the solution with x[.].c[0] given; returns also the field at order 0 in x[.].c[1]
template<int ND>static void taylor(int ch,I tau,S<ND>*x,int n){
  static vector<I> A[4][20][10]; double r=ch?-1.0:1.0; int mo=0;
  static S<ND> U[10],V[4][4],M[4][20],Bs[4][20],NN[4],W,DD,DEN,Q,t1,t2; static I tp[24][NO+2];
  for(int i=0;i<4;i++)for(auto&m:TB[ch][i])for(int k=0;k<10;k++)for(auto&t:m.k[k])mo=max(mo,t.o);
  mo=max(mo,5); I pw(1);
  for(int o=0;o<=mo;o++){I f=pw;for(int j=0;j<n;j++){tp[o][j]=f;f=f*I(r*o)*inv(I(j+1));}pw=pw*tau;}
  for(int i=0;i<4;i++)for(size_t q=0;q<TB[ch][i].size();q++)for(int k=0;k<10;k++){auto&v=TB[ch][i][q].k[k];auto&a=A[i][q][k];a.assign(v.empty()?0:n,I(0));if(!v.empty())for(int j=0;j<n;j++)for(auto&t:v)a[j]=a[j]+I(t.c)*tp[t.o][j];}
  // scalar series g=224*(3+2p)^3 or 224*(2+3s)^3 ; alpha,beta,gamma of the lambda-denominator
  double g3[4]={27,54,36,8},g3s[4]={8,36,54,27};
  auto sc=[&](int j,int which)->I{I z(0);auto add=[&](double c,int o){z=z+I(c)*tp[o][j];};
    if(which==0){for(int o=0;o<4;o++)add(224*(ch?g3s[o]:g3[o]),o);}
    if(which==1){if(ch)add(27,2);else add(27,0);}
    if(which==2){if(ch){add(-24,1);add(9,2);}else{add(-24,1);add(9,0);}}
    if(which==3){if(ch){add(-8,0);add(-24,1);add(-18,2);}else{add(-18,0);add(-24,1);add(-8,2);}} return z;};
  static const int A_[4]={1,1,2,2};
  for(int j=0;j<n;j++){
    for(int k=0;k<10;k++){D<ND>&z=U[k].c[j];clr(z);if(k==0){if(j==0)z.v=I(1);}else if(k==1)z=x[0].c[j];else conv(z,U[k-1],U[1],j);}
    for(int a=1;a<4;a++)for(int k=0;k<4;k++){D<ND>&z=V[a][k].c[j];clr(z);if(k==0){if(j==0)z.v=I(1);}else if(k==1)z=x[a].c[j];else conv(z,V[a][k-1],V[a][1],j);}
    for(int i=0;i<4;i++){clr(NN[i].c[j]);for(size_t q=0;q<TB[ch][i].size();q++){Mono&m=TB[ch][i][q];
      D<ND>&b=Bs[i][q].c[j];clr(b);for(int k=0;k<10;k++){auto&a=A[i][q][k];if(!a.empty())for(int l=0;l<=j;l++)fms(b,a[l],U[k].c[j-l]);}
      // monomials in v
      int nz=0,ix[3];for(int a=0;a<3;a++)if(m.e[a])ix[nz++]=a;
      if(nz==0){D<ND>&z=NN[i].c[j];z.v=z.v+b.v;for(int d=0;d<ND;d++)z.d[d]=z.d[d]+b.d[d];}
      else{D<ND>&z=M[i][q].c[j];clr(z);
        if(nz==1)z=V[ix[0]+1][m.e[ix[0]]].c[j];
        else if(nz==2)conv(z,V[ix[0]+1][m.e[ix[0]]],V[ix[1]+1][m.e[ix[1]]],j);
        else{ // v1 v2 v3
          static S<ND> v12[4];clr(v12[i].c[j]);conv(v12[i].c[j],V[1][1],V[2][1],j);conv(z,v12[i],V[3][1],j);}
        conv(NN[i].c[j],Bs[i][q],M[i][q],j);}
    }}
    // denominator: den = g (1+u)^2 u^4 Dl,  Dl = al + be u + ga u^2
    {D<ND>&w=W.c[j];clr(w);w.v=(j==0?I(1):I(0));fms(w,I(2),U[1].c[j]);fms(w,I(1),U[2].c[j]);}
    {D<ND>&w=DD.c[j];clr(w);w.v=sc(j,1);for(int l=0;l<=j;l++){fms(w,sc(l,2),U[1].c[j-l]);fms(w,sc(l,3),U[2].c[j-l]);}}
    clr(t1.c[j]);conv(t1.c[j],W,U[4],j);clr(t2.c[j]);conv(t2.c[j],t1,DD,j);
    clr(DEN.c[j]);for(int l=0;l<=j;l++)fms(DEN.c[j],sc(l,0),t2.c[j-l]);
    // Q=1/DEN
    {D<ND>&z=Q.c[j];clr(z);if(j==0){I iv=inv(DEN.c[0].v);z.v=iv;for(int d=0;d<ND;d++)z.d[d]=-(iv*iv*DEN.c[0].d[d]);}
      else{D<ND> y;clr(y);for(int l=1;l<=j;l++)fma_(y,DEN.c[l],Q.c[j-l]);clr(z);fma_(z,y,Q.c[0]);z.v=-z.v;for(int d=0;d<ND;d++)z.d[d]=-z.d[d];}}
    // right hand sides
    static S<ND> uq;clr(uq.c[j]);conv(uq.c[j],U[1],Q,j);
    I f=inv(I(j+1));
    for(int i=0;i<4;i++){D<ND> y;clr(y);conv(y,NN[i],i?Q:uq,j);if(!i){y.v=-y.v;for(int d=0;d<ND;d++)y.d[d]=-y.d[d];}
      else{if(A_[i]==2){y.v=I(2)*y.v;for(int d=0;d<ND;d++)y.d[d]=I(2)*y.d[d];}if(ch){y.v=y.v-x[i].c[j].v;for(int d=0;d<ND;d++)y.d[d]=y.d[d]-x[i].c[j].d[d];}}
      y.v=y.v*f;for(int d=0;d<ND;d++)y.d[d]=y.d[d]*f;x[i].c[j+1]=y;}
  }}
struct Mat{double a[4][4];}; struct IM{I a[4][4];};
static IM mul(const IM&x,const IM&y){IM r;for(int i=0;i<4;i++)for(int j=0;j<4;j++){I z(0);for(int k=0;k<4;k++)z=z+x.a[i][k]*y.a[k][j];r.a[i][j]=z;}return r;}
static IM toI(const Mat&m){IM r;for(int i=0;i<4;i++)for(int j=0;j<4;j++)r.a[i][j]=I(m.a[i][j]);return r;}
static Mat minv(const Mat&m){double w[4][8];for(int i=0;i<4;i++)for(int j=0;j<8;j++)w[i][j]=j<4?m.a[i][j]:(j-4==i);
 for(int i=0;i<4;i++){int p=i;for(int k=i;k<4;k++)if(fabs(w[k][i])>fabs(w[p][i]))p=k;for(int j=0;j<8;j++)swap(w[i][j],w[p][j]);double q=1/w[i][i];for(int j=0;j<8;j++)w[i][j]*=q;for(int k=0;k<4;k++)if(k!=i){double f=w[k][i];for(int j=0;j<8;j++)w[k][j]-=f*w[i][j];}}
 Mat r;for(int i=0;i<4;i++)for(int j=0;j<4;j++)r.a[i][j]=w[i][j+4];return r;}
// rigorous inverse of a well conditioned matrix after row scaling d
static IM rinv(const Mat&m,const double*d){Mat n=m;for(int i=0;i<4;i++)for(int j=0;j<4;j++)n.a[i][j]/=d[i]; // d powers of two: exact
 Mat c=minv(n);IM P=mul(toI(c),toI(n));double e=0;for(int i=0;i<4;i++){double s=0;for(int j=0;j<4;j++){I z=P.a[i][j]-I(i==j?1.:0.);s+=mag(z);}e=max(e,s*(1+1e-12));}
 if(!(e<0.1)){fprintf(stderr,"matrix inverse not verified\n");throw 2;} double g=e/(1-e)*(1+1e-10); // n^-1=(I+F)c, |F|_inf<=g
 IM r;for(int j=0;j<4;j++){double mx=0;for(int k=0;k<4;k++)mx=max(mx,fabs(c.a[k][j]));for(int i=0;i<4;i++)r.a[i][j]=out(c.a[i][j]-g*mx,c.a[i][j]+g*mx)*inv(I(d[j]));}return r;}
struct Set{double m[4];Mat A;I r[4];double t;int ch;};
static void box(const Set&s,I*X){for(int i=0;i<4;i++){I z(s.m[i]);for(int j=0;j<4;j++)z=z+I(s.A.a[i][j])*s.r[j];X[i]=z;}}
static double p2(double x){return ldexp(1.0,(int)ceil(log2(x)));}
static I tauof(int ch,double t0,double t1,bool plane){if(plane)return I(0);I a=Iexp(ch?-t0:t0),b=Iexp(ch?-t1:t1);return hull(a,b);}
// Only for the plane lambda=infinity, where the flow does not depend on t. The set {ph+R r} is replaced by the points where its trajectories meet
// the section n.(x-m)=0, m the centre, n close to the direction of the flow. This removes the uncertainty along the trajectory, which is only
// a shift of time. For x in the set put T(x)=n.(x-m). While the trajectory of x stays in the box Z, dT/dt=n.f>0 and
// x(section)-x = -T(x)*(average of f/(n.f) along the path), so x(section) is in x-T(x)*g with g=f(Z)/(n.f(Z)). The path stays in Z because
// |T(x)|*|g_i| is smaller than the margin of Z around the set (checked). If a condition fails, the set is left as it is.
static void section(int ch,I*ph,IM&R,const I*r){
  I X[4],Z[4];double m[4],w[4],sc[4],n[4];for(int i=0;i<4;i++){m[i]=mid(ph[i]);I z=ph[i]-I(m[i]);for(int j=0;j<4;j++)z=z+R.a[i][j]*r[j];X[i]=z;w[i]=mag(z);sc[i]=fabs(m[i])+1e-300;}
  S<0> c[4];for(int i=0;i<4;i++)c[i].c[0].v=I(m[i]);taylor<0>(ch,I(0),c,1);double sp=0;for(int i=0;i<4;i++){double f=mid(c[i].c[1].v)/sc[i];sp+=f*f;n[i]=f/sc[i];}
  if(!(sp>1))return; for(int i=0;i<4;i++)n[i]/=sp;                       // slow part near B: not needed
  double T=0,mw=0;for(int i=0;i<4;i++){T+=fabs(n[i])*w[i];mw=max(mw,w[i]/sc[i]);}T*=1+1e-12;if(!(mw<0.05))return;
  double mg[4];for(int i=0;i<4;i++){mg[i]=2*T*fabs(mid(c[i].c[1].v))+w[i]+1e-14*sc[i];double b=(w[i]+mg[i])*(1+1e-12);Z[i]=out(m[i]-b,m[i]+b);}
  I g[4];try{S<0> f[4];for(int i=0;i<4;i++)f[i].c[0].v=Z[i];taylor<0>(ch,I(0),f,1);I nf(0);for(int i=0;i<4;i++)nf=nf+I(n[i])*f[i].c[1].v;if(!(nf.a>0))return;I q=inv(nf);for(int i=0;i<4;i++)g[i]=f[i].c[1].v*q;}catch(int){return;}
  for(int i=0;i<4;i++)if(!(T*mag(g[i])*(1+1e-12)<mg[i]))return;
  I nR[4],nd(0);for(int j=0;j<4;j++){nR[j]=I(0);for(int i=0;i<4;i++)nR[j]=nR[j]+I(n[i])*R.a[i][j];}for(int i=0;i<4;i++)nd=nd+I(n[i])*(ph[i]-I(m[i]));
  for(int i=0;i<4;i++){ph[i]=ph[i]-g[i]*nd;for(int j=0;j<4;j++)R.a[i][j]=R.a[i][j]-g[i]*nR[j];}}
static long nsteps=0;
static double step(Set&s,double hmax,bool plane){
  I X[4];box(s,X);S<0> c[4];for(int i=0;i<4;i++)c[i].c[0].v=I(s.m[i]);
  taylor<0>(s.ch,tauof(s.ch,s.t,s.t,plane),c,NO);
  double sc[4],h=hmax;for(int i=0;i<4;i++){sc[i]=fabs(s.m[i])+0.05*mag(c[i].c[1].v);h=min(h,0.9*pow(1e-14*sc[i]/(mag(c[i].c[NO].v)+1e-300),1.0/NO));}
  I Z[4];S<0> z[4];
  for(int tr=0;;tr++){ if(tr>40){fprintf(stderr,"step size underflow t=%g\n",s.t);throw 3;}
    h=ldexp(floor(ldexp(h,20)),-20);if(h<=0)throw 3; I T=tauof(s.ch,s.t,s.t+h,plane);bool ok=false;
    for(int i=0;i<4;i++)Z[i]=X[i];
    try{for(int it=0;it<6&&!ok;it++){S<0> f[4];for(int i=0;i<4;i++)f[i].c[0].v=Z[i];taylor<0>(s.ch,T,f,1);I Y[4];ok=true;
      for(int i=0;i<4;i++){Y[i]=X[i]+I(0,h)*f[i].c[1].v;if(!in(Y[i],Z[i]))ok=false;}
      if(!ok)for(int i=0;i<4;i++){double w=0.1*wid(Y[i])+1e-13*sc[i];Z[i]=hull(Z[i],I(Y[i].a-w,Y[i].b+w));}}
    }catch(int){ok=false;}
    if(ok){for(int i=0;i<4;i++)z[i].c[0].v=Z[i];try{taylor<0>(s.ch,T,z,NO+1);}catch(int){ok=false;}
      if(ok){double hp=pow(h,NO+1);for(int i=0;i<4;i++){double e=wid(z[i].c[NO+1].v)*hp;if(e>1e-13*sc[i]&&e>1e-3*wid(X[i]))ok=false;}}}
    if(ok)break;h*=0.75;}
  static S<4> J[4];for(int i=0;i<4;i++){clr(J[i].c[0]);J[i].c[0].v=X[i];J[i].c[0].d[i]=I(1);}
  taylor<4>(s.ch,tauof(s.ch,s.t,s.t,plane),J,NO);
  I ph[4];IM K;I H(h),pw(1);for(int i=0;i<4;i++){ph[i]=I(0);for(int j=0;j<4;j++)K.a[i][j]=I(0);}
  for(int k=0;k<=NO;k++){for(int i=0;i<4;i++){ph[i]=ph[i]+c[i].c[k].v*pw;for(int j=0;j<4;j++)K.a[i][j]=K.a[i][j]+J[i].c[k].d[j]*pw;}pw=pw*H;}
  for(int i=0;i<4;i++)ph[i]=ph[i]+z[i].c[NO+1].v*pw;
  IM R=mul(K,toI(s.A));if(plane)section(s.ch,ph,R,s.r);double d[4],m2[4];for(int i=0;i<4;i++){m2[i]=mid(ph[i]);d[i]=p2(fabs(m2[i])+0.05*sc[i]+1e-200);}
  // QR in scaled coordinates, columns sorted by size
  double Qm[4][4];int o[4]={0,1,2,3};double nm[4];for(int j=0;j<4;j++){nm[j]=0;for(int i=0;i<4;i++){Qm[i][j]=mid(R.a[i][j])/d[i]*max(mag(s.r[j]),1e-30);nm[j]+=Qm[i][j]*Qm[i][j];}}
  sort(o,o+4,[&](int a,int b){return nm[a]>nm[b];});Mat q;
  for(int jj=0;jj<4;jj++){double v[4];for(int i=0;i<4;i++)v[i]=Qm[i][o[jj]];double n0=0;for(int i=0;i<4;i++)n0+=v[i]*v[i];
    for(int rep=0;rep<2;rep++)for(int k=0;k<jj;k++){double p=0;for(int i=0;i<4;i++)p+=v[i]*q.a[i][k];for(int i=0;i<4;i++)v[i]-=p*q.a[i][k];}
    double n1=0;for(int i=0;i<4;i++)n1+=v[i]*v[i];
    if(!(n1>1e-24*n0)||n1==0){ // complete by a unit vector
      double best=-1;double bv[4];for(int e=0;e<4;e++){double w[4]={0,0,0,0};w[e]=1;for(int rep=0;rep<2;rep++)for(int k=0;k<jj;k++){double p=0;for(int i=0;i<4;i++)p+=w[i]*q.a[i][k];for(int i=0;i<4;i++)w[i]-=p*q.a[i][k];}double nn=0;for(int i=0;i<4;i++)nn+=w[i]*w[i];if(nn>best){best=nn;memcpy(bv,w,sizeof bv);}}memcpy(v,bv,sizeof v);n1=best;}
    for(int i=0;i<4;i++)q.a[i][jj]=v[i]/sqrt(n1);}
  Set n;n.t=s.t+h;n.ch=s.ch;for(int i=0;i<4;i++){n.m[i]=m2[i];for(int j=0;j<4;j++)n.A.a[i][j]=q.a[i][j]*d[i];}
  IM iv=rinv(n.A,d),G=mul(iv,R);
  for(int i=0;i<4;i++){I y(0);for(int j=0;j<4;j++)y=y+G.a[i][j]*s.r[j]+iv.a[i][j]*(ph[j]-I(m2[j]));n.r[i]=y;}
  s=n;nsteps++;if(getenv("DBG")){I X[4];box(s,X);printf("h=%g",h);for(int i=0;i<4;i++)printf(" %g(%g)",mid(X[i]),wid(X[i]));printf(" r");for(int i=0;i<4;i++)printf(" %.2g",wid(s.r[i]));printf("\n");}return h;}
static void show(const Set&s,const char*nm){I X[4];box(s,X);printf("%s t=%.6f chart %d:",nm,s.t,s.ch);for(int i=0;i<4;i++)printf(" [%.10g,%.10g]",X[i].a,X[i].b);printf("  steps %ld\n",nsteps);fflush(stdout);}
struct Base{double x[4];Mat S;IM Si;};
static Base rd(FILE*f){Base b;for(int i=0;i<4;i++)if(fscanf(f,"%lf",&b.x[i])!=1)exit(2);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(fscanf(f,"%lf",&b.S.a[i][j])!=1)exit(2);
 double d[4];for(int i=0;i<4;i++)d[i]=p2(fabs(b.x[i]));b.Si=rinv(b.S,d);return b;}
// field and Jacobian in the coordinates y=S^-1(x-c) on the box |y_j|<=R_j, tau in T (chart 0)
static void loc(const Base&b,const double*R,I T,IM&G,I*g0){S<4> x[4];for(int i=0;i<4;i++){clr(x[i].c[0]);I z(b.x[i]);for(int j=0;j<4;j++)z=z+I(b.S.a[i][j])*I(-R[j],R[j]);x[i].c[0].v=z;x[i].c[0].d[i]=I(1);}
 taylor<4>(0,T,x,1);IM J;for(int i=0;i<4;i++)for(int j=0;j<4;j++)J.a[i][j]=x[i].c[1].d[j];G=mul(mul(b.Si,J),toI(b.S));
 S<0> y[4];for(int i=0;i<4;i++)y[i].c[0].v=I(b.x[i]);taylor<0>(0,T,y,1);for(int i=0;i<4;i++){I z(0);for(int j=0;j<4;j++)z=z+b.Si.a[i][j]*y[j].c[1].v;g0[i]=z;}}
static double lammax(const IM&G,int lo){double m=-1e300;for(int i=lo;i<4;i++){double r=G.a[i][i].b;for(int j=lo;j<4;j++)if(j!=i)r+=0.5*mag(G.a[i][j]+G.a[j][i]);m=max(m,r+1e-12*fabs(r));}return m;}
static bool inball(const Set&s,const Base&b,double R,double*val){I X[4];/* y=S^-1(m-c)+S^-1 A r */IM Q=mul(b.Si,toI(s.A));double n=0;for(int i=0;i<4;i++){I z(0);for(int j=0;j<4;j++)z=z+b.Si.a[i][j]*(I(s.m[j])-I(b.x[j]))+Q.a[i][j]*s.r[j];n+=mag(z)*mag(z);}(void)X;*val=sqrt(n)*(1+1e-12);return *val<R;}
int main(int c,char**v){
  double tmax=c>1?atof(v[1]):60; const char*part=c>2?v[2]:"all"; if(strcmp(part,"all")&&strcmp(part,"AB")&&strcmp(part,"BQ")){printf("RESULT NOT VERIFIED (unknown part)\n");return 1;}
  FILE*f=fopen("tables.txt","r");int ch,i,e1,e2,e3,k,o;double co;
  while(fscanf(f,"%d %d %d %d %d %d %d %lf",&ch,&i,&e1,&e2,&e3,&k,&o,&co)==8){auto&L=TB[ch][i];Mono*m=0;for(auto&q:L)if(q.e[0]==e1&&q.e[1]==e2&&q.e[2]==e3)m=&q;if(!m){Mono q;q.e[0]=e1;q.e[1]=e2;q.e[2]=e3;L.push_back(q);m=&L.back();}m->k[k].push_back({o,co});}fclose(f);
  if(c>4&&atoi(v[4])==1)for(int h=0;h<2;h++)for(auto&m:TB[h][3])if(m.e[0]==0&&m.e[1]==0&&m.e[2]==0)for(int q=0;q<10;q++)for(auto&t:m.k[q])t.c*=1.0001;
  {size_t nt=0;for(int h=0;h<2;h++)for(int q=0;q<4;q++)for(auto&m:TB[h][q])for(int l=0;l<10;l++)nt+=m.k[l].size();printf("terms read: %zu\n",nt);if(nt!=2544){printf("RESULT NOT VERIFIED (tables.txt)\n");return 1;}}
  f=fopen("bases.txt","r");if(!f){printf("RESULT NOT VERIFIED (bases.txt)\n");return 1;}Base A=rd(f),B=rd(f),Q=rd(f);fclose(f);bool ok=true;
  // 1. trapping ball at B for p in [0,p0]
  double RB=c>3?atof(v[3]):1e-7,p0=ldexp(1.0,-36),tB=-36*log(2.0);double R4[4]={RB,RB,RB,RB};IM G;I g[4];loc(B,R4,I(0,p0),G,g);double mu=-lammax(G,0),gn=0;for(int j=0;j<4;j++)gn+=mag(g[j])*mag(g[j]);gn=sqrt(gn);
  bool okB=mu>0&&gn<mu*RB;ok&=okB;printf("ball at B, radius %g, p<=2^-36: contraction rate %.4f, defect %.3e < rate*radius %.3e : %s\n",RB,mu,gn,mu*RB,okB?"trapping":"NOT VERIFIED");
  // 2. unstable manifold of A in the plane p=0: cone conditions
  double rA=1e-7,Lc=0.002;double RA[4]={rA,rA,rA,rA};loc(A,RA,I(0),G,g);
  // |eta|<=Lc|xi| forward invariant for differences and xi expanding; block: exit in xi, entry in eta
  double a11=G.a[0][0].a,b1=0,c1=0;for(int j=1;j<4;j++){b1+=mag(G.a[0][j])*mag(G.a[0][j]);c1+=mag(G.a[j][0])*mag(G.a[j][0]);}b1=sqrt(b1);c1=sqrt(c1);double nu=lammax(G,1);gn=0;for(int j=0;j<4;j++)gn=max(gn,mag(g[j]));
  bool cone=(a11-b1*Lc>0)&&(c1+nu*Lc<Lc*(a11-b1*Lc)); // on |eta|=Lc|xi|: |eta|'<=c1|xi|+nu|eta| , |xi|'>=(a11-b1 Lc)|xi|
  // cone |xi|<=|eta|... block conditions on the box with eta-ball radius rA
  bool blk=(a11*rA-b1*rA-gn>0)&&(nu*rA+c1*rA+2*gn<0); bool okA=cone&&blk&&nu<0;ok&=okA;
  printf("block at A, half width %g: expansion %.4f, contraction %.4f, coupling %.2e %.2e, defect %.1e : %s\n",rA,a11,nu,b1,c1,gn,okA?"unstable curve is a graph of slope <= 0.002":"NOT VERIFIED");
  if(!ok){printf("RESULT NOT VERIFIED (ball at B or block at A)\n");return 1;}
  double epsA=2*gn/min(a11,-nu); // distance of the true fixed point from the centre is below this
  int branches=0;try{
  if(!strcmp(part,"all")||!strcmp(part,"AB"))for(int sg=-1;sg<=1;sg+=2){ // follow both branches; one must reach the ball at B
    // The unstable curve meets the face xi=sg*rA in one point; there |eta|<=Lc*(rA+epsA)+epsA. The start set is this point with this
    // uncertainty in eta and none in xi, plus the rounding of the centre m, carried to the coordinates by the verified inverse Si.
    Set s;s.t=0;s.ch=0;I dl[4];for(int i=0;i<4;i++){I z=I(A.x[i])+I(sg*rA)*I(A.S.a[i][0]);s.m[i]=mid(z);dl[i]=z-I(s.m[i]);}s.A=A.S;
    double et=(Lc*(rA+epsA)+epsA)*(1+1e-12);for(int j=0;j<4;j++){I z(0);for(int i=0;i<4;i++)z=z+A.Si.a[j][i]*dl[i];s.r[j]=j?z+I(-et,et):z;}
    // u increases towards B
    if((s.m[0]-A.x[0])*(B.x[0]-A.x[0])<0)continue; branches++;double val=1e9;bool hit=false;show(s,"A->B start");
    while(s.t<12){step(s,0.05,true);if(nsteps%100==0)show(s,"   ");I X[4];box(s,X);if(fabs(X[0].a-B.x[0])<0.05*B.x[0]&&inball(s,B,RB,&val)){hit=true;break;}}
    show(s,"A->B end  ");printf("distance to B in the ball norm %.3e : %s\n",val,hit?"CONNECTED A->B":"NOT REACHED");ok&=hit;}
  if(strcmp(part,"BQ"))ok&=branches==1;
  if(!strcmp(part,"all")||!strcmp(part,"BQ")){nsteps=0;Set s;s.t=ldexp(ceil(ldexp(tB,20))-1,-20);s.ch=0;for(int i=0;i<4;i++){s.m[i]=B.x[i];}s.A=B.S;for(int j=0;j<4;j++)s.r[j]=I(-RB,RB);show(s,"B->Q start");double nx=ceil(s.t);
    while(s.t<tmax){double hm=0.1;if(s.ch==0&&s.t<0)hm=min(hm,-s.t);if(s.t+hm>nx)hm=nx-s.t;step(s,hm,false);if(s.t==0)s.ch=1;if(s.t==nx){if(((long)nx)%4==0)show(s,"   ");nx+=1;}}
    show(s,"B->Q end  ");
    // write the end set in the scaling chart X=w1 s^(3/2), Y=w2 s^(1/2)
    I X[4];box(s,X);I e1=Iexp(-0.5*s.t),e3=Iexp(-1.5*s.t);X[1]=X[1]*e3;X[2]=X[2]*e1;printf("END sigma=%.17g ",exp(-0.5*s.t));for(int i=0;i<4;i++)printf("[%.17g,%.17g] ",X[i].a,X[i].b);printf("\n");}
  }catch(int e){printf("integration stopped: code %d after %ld steps\n",e,nsteps);ok=false;}
  printf("RESULT %s\n",ok?"ALL CHECKS PASSED":"NOT VERIFIED");return ok?0:1;}
