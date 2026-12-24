// charged_gb6.cpp : interval arithmetic for static charged black holes of Einstein-Gauss-Bonnet-Maxwell theory in D=6 (n=4), Lambda<=0, alpha>=0.
// It proves, box by box, that a deformed energy of the scalar perturbations with any l>=2 is positive: the criterion of Theorem 11 of
// "Low multipoles decide" (github.com/arhancanli/quantavane-lovelock-de-sitter-stability, version 2.0), here called (C). What follows from it: README.md.
// Units r_h=1, x=1/r=1-h, W=psi+a psi^2+L (L=|lambda|, lambda=Lambda/10), f=K-psi/x^2, sphere constant K. PAR 0 and 1: K=1. PAR 2: L=1, 0<=K<=1, the holes with |lambda| r_h^2=1/K>=1 in other units, a=alpha |lambda|.
//  om=1-Q^2/Q^2_ext, mu=K+aK^2+L+Q2, Qe=K+(aK^2+5L)/3, Y=A+4a x^5(mu-Q2 x^3), A=1-4aL, q=sqrt(Y)=W', X=2x^3(5mu-8Q2 x^3)/q, e=xi/X=24 Q2 x^3/(5mu-8Q2 x^3), t=a x^2 X/q, tau=rT'/T=3-t.
//  f=(2/G)h(om Bb+h Cb), G=1+q+2aKx^2; F=rf'=X/2-2(K-f).   p=X/H, H=X+m, m=l(l+3)K-4K>=6K; the variable ph=p(X+6K)/X runs over [0,1], so all l>=2 are in the box.
// First deformation, s=-sg F, sg=(S0+S1 h)/20: (C) times p is
//  (J(1-sg)^2/(2p)+sg(1-sg))F^2 - (Xf/2)(sg tau+(1-sg)e) + f F(sg tau p+(1-p)(1-sg)e+r sg'(r)) - (e(1-p)/(2+e p))((1-sg)F+f tau p)^2 > 0,  J tau^2=3(2-t)^2+e t.
// Charts: near1 om=h v; near2 h=om v (v in [0,1]; f=s^2 fh, F=s Fh, s=max(h,om), the inequality is divided by s^2, so the extremal hole is inside); mid; far (x<=x0).
// Holes with T''(r_h)<0, that is 6-t^2-e t<0 at r_h, are left out: there tensor modes grow. Outward rounding; natural form, mean value form, faces of monotone directions.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <ctime>
#include <string>
using namespace std;
struct Iv{ double a,b; Iv(double x=0):a(x),b(x){} Iv(double x,double y):a(x),b(y){} };
// outward: |v|*2.3e-16 >= one unit in the last place of v (which is at most 2^-52|v|), so the rounded difference is at most nextafter(v,-inf); 1e-300 covers tiny numbers. Checked in "round".
static inline double D(double v){return v-(fabs(v)*2.3e-16+1e-300);} static inline double U(double v){return v+(fabs(v)*2.3e-16+1e-300);}
static bool bad=false;
static inline Iv operator+(Iv x,Iv y){return Iv(D(x.a+y.a),U(x.b+y.b));} static inline Iv operator-(Iv x){return Iv(-x.b,-x.a);} static inline Iv operator-(Iv x,Iv y){return x+(-y);}
static inline Iv operator*(Iv x,Iv y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return Iv(D(min(min(p,q),min(r,s))),U(max(max(p,q),max(r,s))));}
static inline Iv inv(Iv x){ if(!(x.a>0||x.b<0)){bad=true;return Iv(-1e300,1e300);} return Iv(D(1/x.b),U(1/x.a));} static inline Iv operator/(Iv x,Iv y){return x*inv(y);}
static inline Iv sq(Iv x){double l=(x.a<=0&&x.b>=0)?0:min(fabs(x.a),fabs(x.b)),h=max(fabs(x.a),fabs(x.b));return Iv(max(0.0,D(l*l)),U(h*h));} static inline Iv rt(Iv x){ if(!(x.a>0)){bad=true;return Iv(0,1e300);} return Iv(D(sqrt(x.a)),U(sqrt(x.b)));}
static inline double inv(double x){return 1/x;} static inline double sq(double x){return x*x;} static inline double rt(double x){return sqrt(x);}
const int NV=5;
template<class T> struct Du{ T v; T d[NV]; Du(double x=0):v(x){for(int i=0;i<NV;i++)d[i]=T(0.0);} };
template<class T> Du<T> operator+(const Du<T>&x,const Du<T>&y){Du<T> r;r.v=x.v+y.v;for(int i=0;i<NV;i++)r.d[i]=x.d[i]+y.d[i];return r;}
template<class T> Du<T> operator-(const Du<T>&x,const Du<T>&y){Du<T> r;r.v=x.v-y.v;for(int i=0;i<NV;i++)r.d[i]=x.d[i]-y.d[i];return r;}
template<class T> Du<T> operator*(const Du<T>&x,const Du<T>&y){Du<T> r;r.v=x.v*y.v;for(int i=0;i<NV;i++)r.d[i]=x.d[i]*y.v+x.v*y.d[i];return r;}
template<class T> Du<T> inv(const Du<T>&x){Du<T> r;r.v=inv(x.v);T k=-(r.v*r.v);for(int i=0;i<NV;i++)r.d[i]=k*x.d[i];return r;}
template<class T> Du<T> operator/(const Du<T>&x,const Du<T>&y){return x*inv(y);}
template<class T> Du<T> sq(const Du<T>&x){Du<T> r;r.v=sq(x.v);for(int i=0;i<NV;i++)r.d[i]=T(2.0)*x.v*x.d[i];return r;}
template<class T> Du<T> rt(const Du<T>&x){Du<T> r;r.v=rt(x.v);T k=T(0.5)*inv(r.v);for(int i=0;i<NV;i++)r.d[i]=k*x.d[i];return r;}
template<class N> N operator*(double c,const N&x){return N(c)*x;} template<class N> N operator+(double c,const N&x){return N(c)+x;} template<class N> N operator-(double c,const N&x){return N(c)-x;}
template<class N> N operator/(double c,const N&x){return N(c)/x;}
static double PHU=1,S0=0,S1=2; // sg=(S0+S1 h)/20, increasing outwards; r sg'(r)=S1 x/20 gives the extra term + f F p S1 x/20
template<class N> N Gfun(N f,N F,N X,N e,N t,N p,N s,N h,N ip){ N sg=(N(S0)+S1*h)/N(20.0),sx=S1*(1.0-h)/N(20.0),o=1.0-sg,tau=3.0-t,J=(3.0*sq(2.0-t)+e*t)/sq(tau),q=1.0-p; return (0.5*J*sq(o)*ip+sg*o)*sq(F)-0.5*X*f*(sg*tau+o*e)+s*f*F*(sg*tau*p+q*o*e+sx)-e*q/(2.0+e*p)*sq(o*F+s*f*tau*p); }
// CORNER (a<=0.05, om<=0.15): second deformation, for near-extremal holes with small a.  s=-(1-o)F, o=1/(M1+e^2/(A0 e+B0)) (e decreases outwards, r e'=-e(3+e)), and the term
//  (f xi kappa/(m tau) (Z-u)^2)' with kappa=c Xi/(4F), Xi=xi/(1+be xi/g). Inequality: G (1+ep/2+E) > (e(1-p)/2)(o F+tau p f-2 ph (o F+2 tau p f))^2, ph=(c/4) Xi f/F,
//  E=(c/4) Xi [1-(6+tau+2ep) f/F-f F'/F^2+be (3+tau) Xi f/F-(c/4)(xi/(1+be xi/g)) f/F^2], F'=rF'(r)=2F-(X/2)(tau-e), xi/g=e p X/(X(1-p)+4Kp).
static int CORN=0; static const double M1=1.1,A0=32,B0=60,CC=2,BE=1;
template<class N> void ofun(N e,N tau,N&o,N&sx){ N den=A0*e+B0,oi=M1+sq(e)/den; o=1.0/oi; sx=-1.0*(e*(2.0*e*den-A0*sq(e))/sq(den)*sq(o)*(3.0+e)); }
template<class N> N operator+(const N&x,double c){return x+N(c);}
template<class N> N Gcor(N f,N F,N X,N e,N t,N p,N s,N K,N ip){ N tau=3.0-t,J=(3.0*sq(2.0-t)+e*t)/sq(tau),q=1.0-p,o,sx; ofun(e,tau,o,sx); N sg=1.0-o,ep=e*p;
  N g=(0.5*J*sq(o)*ip+sg*o)*sq(F)-0.5*X*f*(sg*tau+o*e)+s*f*F*(sg*tau*p+q*o*e+sx);
  N xg=ep*X/(X*q+4.0*K*p),wb=1.0/(1.0+BE*xg),Xi=xg*wb,fF=s*f/F,fF2=f/sq(F),Fx=2.0*s*F-0.5*X*(tau-e),ph=(CC/4)*Xi*fF; N E=(CC/4)*Xi*(1.0-(6.0+tau+2.0*ep-BE*(3.0+tau)*Xi)*fF-fF2*Fx-(CC/4)*wb*e*X*fF2);
  return g*(1.0+0.5*ep+E)-0.5*e*q*sq(o*F+s*tau*p*f-2.0*ph*(o*F+2.0*s*tau*p*f)); }
static bool TF=false; // t=a x^2 X/q = 5/2-(5A+3v)/(2Y), v=4a Q2 x^8: two forms of the same number, the second is used for PAR 0
template<class N> struct Bg{N mu,Q2,Qe,Y,q,X,e,t;};
template<class N> Bg<N> bg(N K,N L,N a,N om,N x,N A4){ Bg<N> b; N aK=a*sq(K),x2=sq(x),x3=x*x2; b.Qe=K+(aK+5.0*L)/N(3.0); b.Q2=(1.0-om)*b.Qe; b.mu=K+aK+L+b.Q2; if(TF){ N Q4=(1.0-om)*(4.0*a*(1.0+a/N(3.0))+5.0*(1.0-A4)/N(3.0)),M4=4.0*a*(1.0+a)+(1.0-A4)+Q4; b.Y=A4+x2*x3*(M4-Q4*x3); } else b.Y=A4+4.0*a*x2*x3*(b.mu-b.Q2*x3); b.q=rt(b.Y); N w=5.0*b.mu-8.0*b.Q2*x3; b.X=2.0*x3*w/b.q; b.e=24.0*b.Q2*x3/w; if(TF){ N w3=4.0*a*b.Q2*sq(x3)*x2; b.t=2.5-(2.5*A4+1.5*w3)/b.Y; } else b.t=a*x2*b.X/b.q; return b; }
// the function: reg 1,2 near charts; 3 middle. par: K,L,a given; z: see main
template<class N> N val(int reg,N K,N L,N a,N om,N h,N s,N v,N ph,N A4){ N x=1.0-h; Bg<N> b=bg(K,L,a,om,x,A4); N x2=sq(x),x3=x*x2,f,F; N p=ph*b.X/(b.X+6.0*K),ip=(1.0+6.0*K/b.X)/N(PHU); // ip <= 1/p, PHU = upper end of ph in the box
  if(reg==3){ f=K+2.0*(L/x2-x3*(b.mu-b.Q2*x3))/(1.0+b.q); F=0.5*b.X-2.0*(K-f); if(CORN)return Gcor(f,F,b.X,b.e,b.t,p,N(1.0),K,ip); return Gfun(f,F,b.X,b.e,b.t,p,N(1.0),h,ip); }
  N aK=a*sq(K),G=1.0+b.q+2.0*a*K*x2,p5=3.0+x*(6.0+x*(9.0+x*(12.0+x*(15.0+x*(10.0+5.0*x))))),dp=x*(6.0+x*(18.0+x*(36.0+x*(60.0+x*(50.0+30.0*x))))),w=1.0+x+x2,L3=L/(3.0*x2);
  N Bb=b.Qe*x3*w,Cb=K*sq(w)+aK*x2*(3.0+x*(2.0+x))/N(3.0)+L3*p5,xC=2.0*K*x*w*(1.0+2.0*x)+aK*x2*(6.0+x*(6.0+4.0*x))/N(3.0)+L3*(dp-2.0*p5),U1=3.0*b.Qe*x3*(-1.0+2.0*x3),U2=2.0*x*Cb-h*xC,i=2.0/G;
  N gx=a*x2*(b.X+4.0*K)/G; if(reg==1){f=i*(v*Bb+Cb);F=i*(v*U1+U2)+s*f*gx;} else {f=i*v*(Bb+v*Cb);F=i*(U1+v*U2)+s*f*gx;} if(CORN)return Gcor(f,F,b.X,b.e,b.t,p,s,K,ip); return Gfun(f,F,b.X,b.e,b.t,p,s,h,ip); }
// region: par 0: K=1, a=a0..a1, A=1-4aL in (0,1], z=(A,a,om|..); par 1: K=1, L in[0,Lm]; par 2: L=1, K in [0,1]
struct Box{ double l[NV],u[NV]; };
static int PAR,REG; static double X0=0.3,H0=0.3;
template<class N> void unpack(const N*z,N&K,N&L,N&a){ if(PAR==0){K=N(1.0);a=z[1];L=(1.0-z[0])/(4.0*a);} else if(PAR==1){K=N(1.0);L=z[0];a=z[1];} else {L=N(1.0);K=z[0];a=z[1];} }
template<class N> N ev(const N*z){ N K,L,a; unpack(z,K,L,a); N A4=PAR==0?z[0]:1.0-4.0*a*L; if(REG==1)return val(1,K,L,a,z[3]*z[2],z[3],z[3],z[2],z[4],A4); if(REG==2)return val(2,K,L,a,z[2],z[2]*z[3],z[2],z[3],z[4],A4); return val(3,K,L,a,z[2],1.0-z[3],N(1.0),N(0.0),z[4],A4); }
static double far(const Iv*z){ Iv K,L,a; unpack(z,K,L,a); Iv om=z[2],x=z[3]; if(PAR==0)L.a=max(L.a,0.0); Bg<Iv> b=bg(K,L,a,om,x,PAR==0?z[0]:1.0-4.0*a*L); Iv x2=sq(x),x3=x*x2,w=5.0*b.mu-8.0*b.Q2*x3,Xt=2.0*w/b.q; Iv P0=w/b.q-4.0*(b.mu-b.Q2*x3)/(1.0+b.q),P1=Iv(4.0)/(1.0+b.q); // F=x^3 P0+(L/x^2)P1, f<=K+(L/x^2)P1/2
  Iv K6=6.0*K,p=(b.X+K6).a>0?z[4]*b.X/(b.X+K6):Iv(0,z[4].b),p3=(b.X+K6).a>0?z[4]*Xt/(b.X+K6):Iv(0,1e300); // second set of bounds uses L>=L.a>0 and p<=1
  // A2 >= p X f/F^2, A1 >= p f/F :  f/F^2 x^6 <= K/P0^2+x^3/(8 P0), x^3 f/F <= K/P0+x^3/2 ; also f/F^2 <= K x^4/(L P1)^2+x^2/(2 L P1), f/F <= K x^2/(L P1)+1/2
  double A2=1e300,A1=1e300; if(P0.a>0){ Iv e2=p3*Xt*(K/sq(P0)+x3/(8.0*P0)),e1=p3*(K/P0+0.5*x3); A2=e2.b;A1=e1.b; } if(P0.a>=0&&L.a>0){ Iv LP=L*P1,e2=p*b.X*(K*sq(x2)/sq(LP)+x2/(2.0*LP)),e1=p*(K*x2/LP+0.5); A2=min(A2,e2.b);A1=min(A1,e1.b); } if(!(A2<1e200&&A1<1e200))return -9;
  if(CORN){ if(!(P0.a>0&&K.a>0))return -9; Iv tau=3.0-b.t,o,sx; ofun(b.e,tau,o,sx); if(!(tau.a>0))return -9; Iv sg=1.0-o,J=(3.0*sq(2.0-b.t)+b.e*b.t)/sq(tau),ep=b.e*p,q=1.0-p; Iv xt=48.0*b.Q2/b.q/(10.0*K); // Xi <= xi/g <= x^6 xt
    Iv R2=K/sq(P0)+x3/(8.0*P0),R1=K/P0+0.5*x3,Xf=x3*xt*R1; Iv neg=(6.0+tau+2.0*ep)*Xf+2.0*Xf+0.5*x3*xt*Xt*b.e*Iv(0,1)*R2+(CC/4)*x3*x3*xt*xt*(10.0*K)*R2; Iv E=Iv(D(-U((CC/4)*neg.b)),U((CC/4)*U((x3*x3*xt).b+U((x3*xt*Xt*tau*R2).b+U((BE*(3.0+tau)*x3*x3*xt*Xf).b)))));
    Iv qf(0,A1),ph(0,((CC/4)*Xf).b); Iv g=0.5*J*sq(o)+p*sg*o-0.5*Iv(0,A2)*(sg*tau+o*b.e)+qf*(sg*tau*p+q*o*b.e+sx); Iv v=g*(1.0+0.5*ep+E)-0.5*ep*q*sq(o+tau*qf-2.0*ph*(o+2.0*tau*qf)); return v.a; }
  Iv sg=(Iv(S0)+S1*(1.0-x))/Iv(20.0),o=1.0-sg,tau=3.0-b.t,J=(3.0*sq(2.0-b.t)+b.e*b.t)/sq(tau),ep=b.e*p;
  Iv v=0.5*J*sq(o)+p*sg*o-0.5*Iv(0,A2)*(sg*tau+o*b.e)-ep*(1.0-p)/(2.0+ep)*sq(o+Iv(0,A1)*tau); if(!(tau.a>0))return -9; return v.a; }
// 1: hole excluded (T''(r_h)<0 everywhere in the box or 1-4aL<=0)
static bool excluded(const Iv*z){ Iv K,L,a; unpack(z,K,L,a); Iv om=REG==1?z[3]*z[2]:z[2]; if((1.0-4.0*a*L).b<=0)return true; if(REG==1&&z[3].a>H0)return true; if(REG==2&&(z[2]*z[3]).a>H0)return true;
  bool sv=bad; bad=false; Iv aK=a*sq(K),Qe=K+(aK+5.0*L)/Iv(3.0),Q2=(1.0-om)*Qe,mu=K+aK+L+Q2,q=1.0+2.0*a*K,Xh=2.0*(5.0*mu-8.0*Q2)/q,th=a*Xh/q; Iv c=6.0-sq(th)-48.0*a*Q2/sq(q); bool r=!bad&&c.b<0; bad=sv; return r; }

static double rnd(){return rand()/(double)RAND_MAX;}
static double wt[5]={1,1,1,1,1},W0,W1;
static int test(const Box&b,int&k){ Iv z[5];for(int j=0;j<5;j++)z[j]=Iv(b.l[j],b.u[j]); if(excluded(z))return 1; Iv om=REG==1?z[2]*z[3]:z[2]; if(om.b<W0||om.a>W1)return 1;
  PHU=b.u[4];double wd=-1;k=0;bad=false; if(REG==4){double g=far(z);if(!bad&&g>0)return 2;double wq=-1;for(int j=0;j<5;j++){double f=(b.u[j]-b.l[j])/wt[j];if(f>wq){wq=f;k=j;}}return 0;} Iv g=ev(z);if(!bad&&g.a>0)return 2;
  Du<Iv> d[5];double sc[5];for(int j=0;j<5;j++){d[j].v=z[j];d[j].d[j]=Iv(1.0);}bad=false;Du<Iv> r=ev(d);
  if(!bad){Iv m[5];for(int j=0;j<5;j++)m[j]=Iv((b.l[j]+b.u[j])/2);Iv gc=ev(m);for(int j=0;j<5;j++){Iv t=r.d[j]*(z[j]-m[j]);gc=gc+t;sc[j]=max(fabs(t.a),fabs(t.b));}if(!bad&&gc.a>0)return 3;
    // monotone directions: if the derivative has one sign, the minimum over the box is on a face
    Iv y[5];bool any=false;for(int j=0;j<5;j++){y[j]=z[j];{if(r.d[j].a>=0){y[j]=Iv(b.l[j]);any|=b.u[j]>b.l[j];}else if(r.d[j].b<=0){y[j]=Iv(b.u[j]);any|=b.u[j]>b.l[j];}}}
    if(any){bad=false;Iv g2=ev(y);if(!bad&&g2.a>0)return 4;bad=false;Du<Iv> e[5];for(int j=0;j<5;j++){e[j].v=y[j];e[j].d[j]=Iv(1.0);}Du<Iv> r2=ev(e);if(!bad){Iv m2[5];for(int j=0;j<5;j++)m2[j]=Iv((y[j].a+y[j].b)/2);Iv g3=ev(m2);for(int j=0;j<5;j++)g3=g3+r2.d[j]*(y[j]-m2[j]);if(!bad&&g3.a>0)return 5;}}
    for(int j=0;j<5;j++)if(b.u[j]>b.l[j]&&sc[j]>wd){wd=sc[j];k=j;}}
  if(wd<=0){wd=-1;for(int j=0;j<5;j++){double f=(b.u[j]-b.l[j])/wt[j];if(f>wd){wd=f;k=j;}}}return 0;}


struct Share{const char*name;int par,reg,corn;double x0,S0,S1,w0,w1;vector<double>a,p;};
static vector<double> grid(double l,double u,int n){vector<double> g;for(int i=0;i<=n;i++)g.push_back(i==0?l:i==n?u:l+(u-l)*i/n);return g;}
static vector<double> join(vector<double> x,vector<double> y){if(x.back()!=y.front()){puts("grid gap");exit(2);}x.insert(x.end(),y.begin()+1,y.end());return x;}
// upper end of x in the middle chart: the smallest double that is >= 1-H0 (the rounded value of 1-H0 lies BELOW 1-H0); 1-x is exact for x in [1/2,1]
static double xtop(){double x=1-H0;while(1.0-x>H0)x=nextafter(x,2.0);return x;}
static vector<Share> shares(){
  auto a1=join(grid(.05,.2,12),grid(.2,3.02,30)),p1=grid(.02,1,10),a2=grid(0,.05,4),a3=grid(0,.25,25),u=grid(0,1,10),u2=grid(0,1,20),a4=grid(0,.05,20);
  // name, PAR, REG (1 near1, 2 near2, 3 mid, 4 far), second deformation (corner) yes/no, x0, S0, S1, om range, a grid, grid of the other parameter (PAR 0: A; PAR 1: L; PAR 2: K)
  return {{"a1_near1",0,1,0,.3,0,2,0,.9,a1,p1},{"a1_near2",0,2,0,.3,0,2,0,.9,a1,p1},{"a1_mid",0,3,0,.3,0,2,0,.9,a1,p1},{"a1_near2_neutral",0,2,0,.3,.5,1.5,.9,1,a1,p1},{"a1_mid_neutral",0,3,0,.3,.5,1.5,.9,1,a1,p1},
   {"a3_near1",2,1,0,.3,0,2,.15,.9,a3,u},{"a3_near2",2,2,0,.3,0,2,.15,.9,a3,u},{"a3_mid",2,3,0,.3,0,2,.15,.9,a3,u},{"a3_near2_neutral",2,2,0,.3,.5,1.5,.9,1,a3,u},{"a3_mid_neutral",2,3,0,.3,.5,1.5,.9,1,a3,u},
   {"a2_near1",1,1,0,.3,0,2,.15,1,a2,u},{"a2_near2",1,2,0,.3,0,2,.15,1,a2,u},{"a2_mid",1,3,0,.3,0,2,.15,1,a2,u},
   {"c1_near1",1,1,1,.1,0,2,0,.15,a4,u2},{"c1_near2",1,2,1,.1,0,2,0,.15,a4,u2},{"c1_mid",1,3,1,.1,0,2,0,.15,a4,u2},{"c1_far",1,4,1,.1,0,2,0,.15,a4,u2},
   {"control_neutral",0,2,0,.3,0,2,.9,1,{.1,.125},{.216,.314}},{"control_corner",1,1,0,.1,0,2,0,.15,{0,.0025},{0,.05}}}; }
static void setup(const Share&s){PAR=s.par;REG=s.reg;TF=PAR==0;CORN=s.corn;X0=s.x0;S0=s.S0;S1=s.S1;W0=s.w0;W1=s.w1;}
static int nparts(const Share&s){return (s.a.size()-1)*(s.p.size()-1);}
static Box start(const Share&s,int k){ setup(s);int m=s.p.size()-1,i=k/m,j=k%m;Box B;double l[5]={s.p[j],s.a[i],W0,0,0},h[5]={s.p[j+1],s.a[i+1],W1,1,1};
  if(REG==1){l[2]=0;h[2]=1;h[3]=H0;} if(REG==3){l[3]=X0;h[3]=xtop();} if(REG==4){l[3]=0;h[3]=X0;} for(int q=0;q<5;q++){B.l[q]=l[q];B.u[q]=h[q];wt[q]=h[q]-l[q];if(!(l[q]<h[q])){puts("bad grid");exit(2);}}return B;}
static string head(const Share&s,int k,const Box&B){char c[600];snprintf(c,600,"%s part %d a=[%.17g,%.17g] par=[%.17g,%.17g] z2=[%.17g,%.17g] z3=[%.17g,%.17g] ph=[%g,%g] om=[%.17g,%.17g] sg=(%g+%g h)/20 corner %d",s.name,k,B.l[1],B.u[1],B.l[0],B.u[0],B.l[2],B.u[2],B.l[3],B.u[3],B.l[4],B.u[4],W0,W1,S0,S1,CORN);return c;}
int main(int c,char**v){ // part NAME k BOXLIMIT DEADLINE(unix time) | parts NAME | box NAME k | names | points NAME < file | sample NAME N | round
  setvbuf(stdout,0,_IOLBF,0); string mode=c>1?v[1]:""; auto S=shares();
  if(mode=="names"){for(auto&s:S)if(string(s.name).compare(0,7,"control"))puts(s.name);return 0;}
  if(mode=="round"){srand(3);long f=0;for(long i=0;i<3000000;i++){double x=ldexp(1+rnd()+rnd()*1e-9,rand()%120-60)*(rand()&1?1:-1);if(i%3==0)x=ldexp(1.0,rand()%120-60)*(rand()&1?1:-1);if(i%3==1)x=nextafter(ldexp(1.0,rand()%120-60),0.0);if(!(D(x)<=nextafter(x,-INFINITY)&&U(x)>=nextafter(x,INFINITY)))f++;}printf("rounding: %ld of 3000000 failed\n",f);return f?1:0;}
  const Share*s=0; if(c>2)for(auto&q:S)if(string(v[2])==q.name)s=&q; if(!s){puts("unknown share or mode, nothing was run");return 2;}
  int N=nparts(*s); if(mode=="parts"){printf("%d\n",N);return 0;}
  if(mode=="points"){setup(*s);double z[5];while(scanf("%lf %lf %lf %lf %lf",z,z+1,z+2,z+3,z+4)==5){Iv y[5];for(int j=0;j<5;j++)y[j]=Iv(z[j]);PHU=z[4];bad=false;bool ex=excluded(y);bad=false;Iv g=ev(y);printf("%.17g %.17g %d %d\n",g.a,g.b,(int)ex,(int)bad);}return 0;}
  if(mode=="sample"&&c>3){double w=1e300,q[5]={0},wu=0;long k=0,err=0;srand(1);for(long i=0;i<atol(v[3]);i++){Box B=start(*s,rand()%N);double z[5];Iv y[5];for(int j=0;j<5;j++){double r=rnd();if(rnd()<.3)r=rnd()<.5?r*r*r*r:1-r*r*r*r;z[j]=B.l[j]+(B.u[j]-B.l[j])*r;y[j]=Iv(z[j]);}if(excluded(y))continue;double om=REG==1?z[2]*z[3]:z[2];if(om<W0||om>W1)continue;PHU=max(z[4],1e-12);bad=false;if(REG==4){double g=far(y);k++;if(g<w){w=g;wu=g;for(int j=0;j<5;j++)q[j]=z[j];}continue;}double g=ev(z);Iv gi=ev(y);if(bad)continue;k++;if(g<gi.a-1e-9*fabs(g)||g>gi.b+1e-9*fabs(g))err++;if(g<w){w=g;wu=gi.b;for(int j=0;j<5;j++)q[j]=z[j];}}
    printf("sample %s points %ld interval errors %ld smallest value %.6g upper end %.6g at %.17g %.17g %.17g %.17g %.17g\n",s->name,k,err,w,wu,q[0],q[1],q[2],q[3],q[4]);return err?1:0;}
  if((mode!="part"&&mode!="box")||c<4){puts("unknown mode, nothing was run");return 2;}
  int k=atoi(v[3]); if(k<0||k>=N){puts("no such part, nothing was run");return 2;} Box B=start(*s,k);string H=head(*s,k,B); if(mode=="box"){printf("BOX %s\n",H.c_str());return 0;}
  if(c<6){puts("usage: part NAME k BOXLIMIT DEADLINE");return 2;} double lim=atof(v[4]),n=0;long dead=atol(v[5]);time_t T=time(0);vector<Box> st{B};int d;const char*why=0;Box b=B;
  while(!st.empty()){b=st.back();st.pop_back();n++;if(n>lim){why="box limit";break;}if(((long)n&1023)==0&&time(0)>dead){why="time limit";break;}if(test(b,d))continue;double m=(b.l[d]+b.u[d])/2;if(!(m>b.l[d]&&m<b.u[d])||b.u[d]-b.l[d]<1e-10){why="box too small";break;}Box q=b;q.u[d]=m;b.l[d]=m;st.push_back(b);st.push_back(q);}
  if(why){printf("LEFT %s boxes %.0f seconds %ld, %s, open at %.8g %.8g %.8g %.8g %.8g\n",H.c_str(),n,(long)(time(0)-T),why,b.l[0],b.l[1],b.l[2],b.l[3],b.l[4]);return 1;}
  printf("CLOSED %s boxes %.0f seconds %ld\n",H.c_str(),n,(long)(time(0)-T));return 0;}
