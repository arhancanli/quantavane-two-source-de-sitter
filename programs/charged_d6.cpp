// D=6 (n=4) charged Gauss-Bonnet holes, Lambda<=0, alpha>=0: the S-deformation s = -sg F, sg = (S0+S1 h)/20, proves that no scalar mode with any l>=2 grows.
// Units r_h=1, x=1/r=1-h, W=psi+a psi^2+L, sphere constant K (K=1: true units; L=1, K<=1: the same holes in other units), om = 1-Q^2/Q^2_ext.
//  mu=K+aK^2+L+Q2, Qe=K+(aK^2+5L)/3, Y=1-4aL+4a x^5(mu-Q2 x^3), q=sqrt(Y), X=2x^3(5mu-8Q2 x^3)/q, e=xi/X=24 Q2 x^3/(5mu-8Q2 x^3), t=a x^2 X/q, tau=3-t.
//  f=(2/G)h(om Bb+h Cb), G=1+q+2aKx^2; F=rf'=X/2-2(K-f).   p=X/H, H=X+m, m>=6K.
// Inequality to prove (criterion (star) times X/(p H)):
//  (J(1-sg)^2/(2p)+sg(1-sg))F^2 - (Xf/2)(sg tau+(1-sg)e) + f F(sg tau p+(1-p)(1-sg)e+r sg'(r)) - (e(1-p)/(2+e p))((1-sg)F+f tau p)^2 > 0,  J tau^2=3(2-t)^2+e t.
// Regimes: NEAR1 om=h v, NEAR2 h=om v (v in [0,1]; f=s^2 fh, F=s Fh, s=max(h,om)), MID direct, FAR x<=x0 with L/x^2 unbounded.
// Holes with T''(r_h)<0 (6-t_h^2-12 v_h/Y_h<0) are left out: there tensor modes grow. Interval arithmetic with outward rounding, natural and mean value form.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <chrono>
using namespace std;
struct Iv{ double a,b; Iv(double x=0):a(x),b(x){} Iv(double x,double y):a(x),b(y){} };
static inline double D(double v){return nextafter(v,-INFINITY);} static inline double U(double v){return nextafter(v,INFINITY);}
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
template<class N> Bg<N> bg(N K,N L,N a,N om,N x){ Bg<N> b; N aK=a*sq(K),x2=sq(x),x3=x*x2; b.Qe=K+(aK+5.0*L)/N(3.0); b.Q2=(1.0-om)*b.Qe; b.mu=K+aK+L+b.Q2; b.Y=1.0-4.0*a*L+4.0*a*x2*x3*(b.mu-b.Q2*x3); b.q=rt(b.Y); N w=5.0*b.mu-8.0*b.Q2*x3; b.X=2.0*x3*w/b.q; b.e=24.0*b.Q2*x3/w; if(TF){ N w3=4.0*a*b.Q2*sq(x3)*x2; b.t=2.5-(2.5*(1.0-4.0*a*L)+1.5*w3)/b.Y; } else b.t=a*x2*b.X/b.q; return b; }
// the function: reg 1,2 near charts; 3 middle. par: K,L,a given; z: see main
template<class N> N val(int reg,N K,N L,N a,N om,N h,N s,N v,N ph){ N x=1.0-h; Bg<N> b=bg(K,L,a,om,x); N x2=sq(x),x3=x*x2,f,F; N p=ph*b.X/(b.X+6.0*K),ip=(1.0+6.0*K/b.X)/N(PHU); // ip <= 1/p, PHU = upper end of ph in the box
  if(reg==3){ f=K+2.0*(L/x2-x3*(b.mu-b.Q2*x3))/(1.0+b.q); F=0.5*b.X-2.0*(K-f); if(CORN)return Gcor(f,F,b.X,b.e,b.t,p,N(1.0),K,ip); return Gfun(f,F,b.X,b.e,b.t,p,N(1.0),h,ip); }
  N aK=a*sq(K),G=1.0+b.q+2.0*a*K*x2,p5=3.0+x*(6.0+x*(9.0+x*(12.0+x*(15.0+x*(10.0+5.0*x))))),dp=x*(6.0+x*(18.0+x*(36.0+x*(60.0+x*(50.0+30.0*x))))),w=1.0+x+x2,L3=L/(3.0*x2);
  N Bb=b.Qe*x3*w,Cb=K*sq(w)+aK*x2*(3.0+x*(2.0+x))/N(3.0)+L3*p5,xC=2.0*K*x*w*(1.0+2.0*x)+aK*x2*(6.0+x*(6.0+4.0*x))/N(3.0)+L3*(dp-2.0*p5),U1=3.0*b.Qe*x3*(-1.0+2.0*x3),U2=2.0*x*Cb-h*xC,i=2.0/G;
  N gx=a*x2*(b.X+4.0*K)/G; if(reg==1){f=i*(v*Bb+Cb);F=i*(v*U1+U2)+s*f*gx;} else {f=i*v*(Bb+v*Cb);F=i*(U1+v*U2)+s*f*gx;} if(CORN)return Gcor(f,F,b.X,b.e,b.t,p,s,K,ip); return Gfun(f,F,b.X,b.e,b.t,p,s,h,ip); }
// region: par 0: K=1, a=a0..a1, A=1-4aL in (0,1], z=(A,a,om|..); par 1: K=1, L in[0,Lm]; par 2: L=1, K in [0,1]
struct Box{ double l[NV],u[NV]; };
static int PAR,REG; static double X0=0.3,H0=0.3;
template<class N> void unpack(const N*z,N&K,N&L,N&a){ if(PAR==0){K=N(1.0);a=z[1];L=(1.0-z[0])/(4.0*a);} else if(PAR==1){K=N(1.0);L=z[0];a=z[1];} else {L=N(1.0);K=z[0];a=z[1];} }
template<class N> N ev(const N*z){ N K,L,a; unpack(z,K,L,a); if(REG==1)return val(1,K,L,a,z[3]*z[2],z[3],z[3],z[2],z[4]); if(REG==2)return val(2,K,L,a,z[2],z[2]*z[3],z[2],z[3],z[4]); return val(3,K,L,a,z[2],1.0-z[3],N(1.0),N(0.0),z[4]); }
static double far(const Iv*z){ Iv K,L,a; unpack(z,K,L,a); Iv om=z[2],x=z[3]; if(PAR==0)L.a=max(L.a,0.0); Bg<Iv> b=bg(K,L,a,om,x); Iv x2=sq(x),x3=x*x2,w=5.0*b.mu-8.0*b.Q2*x3,Xt=2.0*w/b.q; Iv P0=w/b.q-4.0*(b.mu-b.Q2*x3)/(1.0+b.q),P1=Iv(4.0)/(1.0+b.q); // F=x^3 P0+(L/x^2)P1, f<=K+(L/x^2)P1/2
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
int main(int c,char**v){ // charged_d6 PAR REG a0 a1 p0 p1 om0 om1 maxboxes [part parts] | charged_d6 sample PAR REG a0 a1 p0 p1 om0 om1 N
  bool smp=c>1&&v[1][0]=='s'; if(smp){v++;c--;} PAR=atoi(v[1]);REG=atoi(v[2]); TF=PAR==0; double a0=atof(v[3]),a1=atof(v[4]),p0=atof(v[5]),p1=atof(v[6]),w0=atof(v[7]),w1=atof(v[8]); double lim=atof(v[9]); if(c>12)S0=atof(v[12]); if(c>13)S1=atof(v[13]); if(c>14)CORN=atoi(v[14]); if(c>15)X0=atof(v[15]);
  Box B; double lo[5]={p0,a0,w0,0,0},hi[5]={p1,a1,w1,1,1}; if(REG==1){lo[2]=0;hi[2]=1;lo[3]=0;hi[3]=H0;} if(REG==2){lo[3]=0;hi[3]=1;} if(REG==3){lo[3]=X0;hi[3]=1-H0;} if(REG==4){lo[3]=0;hi[3]=X0;}
  if(smp){ double w=1e9,q[5]; srand(1); long k=0; for(long i=0;i<(long)lim;i++){double z[5];Iv zi[5];for(int j=0;j<5;j++){double r=rnd(); if(rnd()<.2)r=rnd()<.5?r*r*r:1-r*r*r; z[j]=lo[j]+(hi[j]-lo[j])*r;zi[j]=Iv(z[j]);} if(excluded(zi))continue; double om=REG==1?z[2]*z[3]:z[2]; if(om<w0||om>w1)continue; bad=false; PHU=max(z[4],1e-12); double g=REG==4?far(zi):ev(z); k++; if(REG!=4){Iv gi=ev(zi); if(!bad&&(g<gi.a-1e-9*fabs(g)||g>gi.b+1e-9*fabs(g)))printf("interval error %g %g %g\n",g,gi.a,gi.b);} if(g<w){w=g;for(int j=0;j<5;j++)q[j]=z[j];} } printf("sample PAR=%d REG=%d points %ld min %.5g at %.4g %.4g %.4g %.4g %.4g\n",PAR,REG,k,w,q[0],q[1],q[2],q[3],q[4]); return 0; }
  int part=c>10?atoi(v[10]):0,parts=c>11?atoi(v[11]):1; for(int j=0;j<5;j++){B.l[j]=lo[j];B.u[j]=hi[j];} double al=lo[1]+(hi[1]-lo[1])*part/parts,au=part+1==parts?hi[1]:lo[1]+(hi[1]-lo[1])*(part+1)/parts; B.l[1]=al;B.u[1]=au;
  vector<Box> st; st.push_back(B); double n=0,mv=0,ex=0,left=0; auto V=[&](const Box&q){double r=1;for(int j=0;j<5;j++)r*=(q.u[j]-q.l[j])/(B.u[j]-B.l[j]);return r;}; double worst=0; auto T0=chrono::steady_clock::now(); Box wb=B;
  while(!st.empty()){ Box b=st.back();st.pop_back();n++; if(n>lim){left=st.size()+1;wb=b;for(auto&q:st)worst+=V(q);worst+=V(b);break;} Iv z[5];for(int j=0;j<5;j++)z[j]=Iv(b.l[j],b.u[j]); if(excluded(z)){ex++;continue;} { Iv om=REG==1?z[2]*z[3]:z[2]; if(om.b<w0||om.a>w1){ex++;continue;} }
    PHU=b.u[4]; double wd=-1;int k=0; bad=false; if(REG==4){ double g=far(z); if(!bad&&g>0)continue; } else { Iv g=ev(z); if(!bad&&g.a>0)continue;
      Du<Iv> d[5],c5[5]; double sc[5]; for(int j=0;j<5;j++){d[j].v=z[j];d[j].d[j]=Iv(1.0);} bad=false; Du<Iv> r=ev(d); if(!bad){ Iv m[5]; for(int j=0;j<5;j++)m[j]=Iv((b.l[j]+b.u[j])/2); Iv gc=ev(m); for(int j=0;j<5;j++){Iv t=r.d[j]*(z[j]-m[j]);gc=gc+t;sc[j]=max(fabs(t.a),fabs(t.b));} if(!bad&&gc.a>0){mv++;continue;} for(int j=0;j<5;j++)if(b.u[j]>b.l[j]&&sc[j]>wd){wd=sc[j];k=j;} } }
    if(wd<=0){ wd=-1; for(int j=0;j<5;j++){static const double wt[5]={1,3,1,1,1}; double f=(b.u[j]-b.l[j])/wt[j];if(f>wd){wd=f;k=j;}} }
    double m=(b.l[k]+b.u[k])/2; if(!(m>b.l[k]&&m<b.u[k])||b.u[k]-b.l[k]<1e-9){printf("LEFT too small box at %.6g %.6g %.6g %.6g %.6g\n",b.l[0],b.l[1],b.l[2],b.l[3],b.l[4]);return 1;} Box q=b;q.u[k]=m;b.l[k]=m;st.push_back(b);st.push_back(q); }
  double sec=chrono::duration<double>(chrono::steady_clock::now()-T0).count(); if(left>0){printf("LEFT PAR=%d REG=%d part %d/%d: %g boxes done, %g open, fraction of volume open %.3g, near %.6g %.6g %.6g %.6g %.6g (%.1f s)\n",PAR,REG,part,parts,n,left,worst,wb.l[0],wb.l[1],wb.l[2],wb.l[3],wb.l[4],sec);return 1;}
  printf("CLOSED PAR=%d REG=%d a=[%g,%g] par=[%g,%g] om=[%g,%g] part %d/%d boxes %g (mean value %g, excluded %g) %s sg=(%g+%g h)/20 (%.1f s)\n",PAR,REG,al,au,p0,p1,w0,w1,part,parts,n,mv,ex,CORN?"CORNER":"",S0,S1,sec); return 0; }
