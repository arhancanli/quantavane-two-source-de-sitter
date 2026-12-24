// One computation for all dimensions D = n+2 >= 100: the variable mu = 1/n runs over the whole interval [0, 1/98]; n is treated as a real number. The end point mu = 0 is included.
// Formulas: README.md. Interval arithmetic with hardware rounding upwards (lower ends are stored with a minus sign).
// usage: allD test | allD control | allD cover c i m (chart c = 1, 2, 3, share i of m) ; exit code 1 if anything fails or stays open
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <cstring>
#include <string>
#include <vector>
using std::vector;using std::string;
// ---------- interval arithmetic: x in [-m, h], rounding mode is upwards all the time
struct V{double m,h;V(){m=h=0;}V(double a){m=-a;h=a;}V(double a,double b){m=-a;h=b;}double lo()const{return -m;}};
static inline double pr(double x,double y){return (x==0||y==0)?0:x*y;}
static inline double mx(double a,double b){return a>b?a:b;} static inline double mn(double a,double b){return a<b?a:b;}
static inline V operator+(const V&a,const V&b){V r;r.m=a.m+b.m;r.h=a.h+b.h;return r;}
static inline V operator-(const V&a){V r;r.m=a.h;r.h=a.m;return r;}
static inline V operator-(const V&a,const V&b){V r;r.m=a.m+b.h;r.h=a.h+b.m;return r;}
static inline V operator*(const V&a,const V&b){V r;r.h=mx(mx(pr(a.m,b.m),pr(a.h,b.h)),mx(pr(-a.m,b.h),pr(a.h,-b.m)));r.m=mx(mx(pr(a.m,-b.m),pr(a.m,b.h)),mx(pr(a.h,b.m),pr(-a.h,b.h)));return r;}
static inline V rec(const V&a){V r;if(a.m<0){r.h=(-1)/a.m;r.m=(-1)/a.h;}else if(a.h<0){r.h=(-1)/a.m;r.m=(-1)/a.h;}else if(a.m==0&&a.h>0){r.h=INFINITY;r.m=(-1)/a.h;}else r.h=r.m=INFINITY;return r;} // third case: the true value is > 0
static inline V operator/(const V&a,const V&b){return a*rec(b);}
static inline V sqr(const V&a){double l=-a.m;V r;if(l>=0){r.h=a.h*a.h;r.m=pr(-l,l);}else if(a.h<=0){r.h=a.m*a.m;r.m=pr(a.h,-a.h);}else{r.h=mx(a.m*a.m,a.h*a.h);r.m=0;}return r;}
static inline V meet(const V&a,const V&b){V r;r.m=mn(a.m,b.m);r.h=mn(a.h,b.h);return r;}
static inline V nneg(const V&a){V r;r.m=mn(a.m,0);r.h=mx(a.h,0);return r;}
static inline V root(const V&a){V r;double l=mx(-a.m,0);r.h=sqrt(mx(a.h,0));double s=sqrt(l);if(s>0)s=std::nextafter(s,0);r.m=-s;return r;}
static inline bool ge0(const V&a){return a.m<=0;} static inline bool le0(const V&a){return a.h<=0;} static inline bool gt0(const V&a){return a.m<0;}
// interval operations against exact integers of 128 bits
static int rounding(){typedef __int128 Z;long bad=0,wide=0;srand(9);auto big=[](){long k=((long)(rand()&0x3fffffff)<<10)|(rand()&1023);return rand()&1?k:-k;};
  for(int i=0;i<40000;i++){long ka=big(),kb=big(),kc=big()>>20;double w=ldexp(1.0,18);V a((double)mn(ka,kb),(double)mx(ka,kb)),b2((double)kc);Z e1=(Z)ka*kc,e2=(Z)kb*kc;V q=a*b2;Z lo=(Z)q.lo(),hi=(Z)q.h;Z mi=e1<e2?e1:e2,ma=e1<e2?e2:e1;bad+=lo>mi||hi<ma;V p2=V((double)ka)*V((double)kb);Z e=(Z)ka*kb;bad+=(Z)p2.lo()>e||(Z)p2.h<e;wide+=p2.lo()<p2.h;
    V A=V((double)ka)*V(w)*V(w),s1=A+V((double)kb),s2=A-V((double)kb),s3=V((double)kb)-A;Z x=(Z)ka<<36;bad+=(Z)s1.lo()>x+kb||(Z)s1.h<x+kb||(Z)s2.lo()>x-kb||(Z)s2.h<x-kb||(Z)s3.lo()>kb-x||(Z)s3.h<kb-x;V u=sqr(V((double)ka));bad+=(Z)u.lo()>(Z)ka*ka||(Z)u.h<(Z)ka*ka;
    V r=rec(V((double)kb==0?1.0:(double)kb))*V((double)(kb?kb:1));bad+=!(r.lo()<=1&&r.h>=1);}
  printf("interval operations against exact integers: 40000 rounds, wrong %ld, inexact products %ld\n",bad,wide);return bad||wide<10000;}
// ---------- logarithm and phi1(x) = (e^x-1)/x by series with a bound of the rest
static const V LN2(ldexp((double)0x162e42fefa39efLL,-53),ldexp((double)0x162e42fefa39f0LL,-53)); // the two neighbours of ln 2 = 0.693147180559945309417...
static V Ln(double x){int k;double m=frexp(x,&k);if(m<0.70710678){m*=2;k--;}V y=(V(m)-V(1))/(V(m)+V(1)),q=sqr(y),p=y,S(0);for(int j=0;j<22;j++){S=S+p/V(2*j+1);p=p*q;}double r=(V(mx(fabs(p.lo()),fabs(p.h)))*V(2)).h;return V(2)*S+V(-r,r)+V(k)*LN2;} // rest below |p|/(45(1-q)), q < 0.03
static double phi1up(double x){V S(0),p(1);V X(x);for(int k=1;k<=60;k++){S=S+p/V(1);p=p*X/V(k+1);}return (S+p*V(2)).h;} // terms x^(k-1)/k!, x <= 20: rest below twice the next term
static double phi1lo(double x){V S(0),p(1);V X(x);for(int k=1;k<=60;k++){S=S+p;p=p*X/V(k+1);}return S.lo();}
static V Phi1(const V&x){return V(phi1lo(mx(x.lo(),0)),x.h<=20?phi1up(x.h):INFINITY);}
static double expneg(double c){if(c<=0)return 1;if(c>700)c=700;V S(0),p(1),C(c);for(int k=1;k<400;k++){S=S+p;p=p*C/V(k);if(k>c&&p.h<1e-18*S.h)break;}return rec(V(S.lo())).h;} // upper bound of e^-c = 1/(sum of positive terms)
// x ln(1/x) on [l,h], 0 <= l
static V xl(double l,double h){auto one=[](double x){return x<=0?V(0):V(x)*(-Ln(x));};V a=one(l),b2=one(h);V r(mn(a.lo(),b2.lo()),mx(a.h,b2.h));if(l<0.3679&&h>0.3678)r.h=mx(r.h,0.36788);return r;}
// ---------- constants that depend on mu
static int NMIN=98;static double MU0=1;                             // mu runs over [0, 1/NMIN], MU0 >= 1/NMIN
static const double BETA1=0.35,GM=16,MA=0.98,S1=0.1; // MA: end of piece 4 and beginning of the tail, m0 >= MA there
static V mu,b,rho,z,zf,p1,p3,p4,m1,m2;static double Rkey[4096];static V Rval[4096]; // zf = 2/(1-mu), z = mu zf
static void setmu(const V&m){static double a=-1,c=-1;if(m.lo()==a&&m.h==c)return;a=m.lo();c=m.h;mu=m;V I(1);p1=I+m;p3=I+V(3)*m;p4=I+V(4)*m-sqr(m);m1=I-m;m2=I-V(2)*m;b=V((V(1)-V(m.h))/(V(1)+V(m.h))).lo();b=V(((V(1)-V(m.h))/(V(1)+V(m.h))).lo(),((V(1)-V(m.lo()))/(V(1)+V(m.lo()))).h);rho=rec(b);zf=V(2)/m1;z=m*zf;for(double&x:Rkey)x=-1;}
static V Rt(double v){V c(1),p(1),S(0),x(v);int k=2;for(;k<70;k++){c=k==2?(z+V(1))/V(2):c*(z+V(k-1))/V(k);S=S+c*p;p=p*x;}V tail=c*p/(V(1)-x);S.h=(S+tail).h;return S;} // sum (z+1)...(z+k-1) v^(k-2)/k!, v <= 1/2, coefficients fall because z < 1
static V Rc(double v){unsigned long q;memcpy(&q,&v,8);unsigned i=(unsigned)((q*0x9E3779B97F4A7C15ul)>>52);if(Rkey[i]!=v){Rval[i]=Rt(v);Rkey[i]=v;}return Rval[i];}
// ---------- one box of holes
struct Hole{int ch;double w;V e,l,be,nu,G,g,a0,aG,ag,K,la,La,D,qh,qg,xh,yh,c1,c,cb,cg,c0g,zt,cp,x1,q1,th1,gp,gr,g1,i0,B0,b1,gg;}; // aG = a0 G, ag = a0 G/beta, qg = q^/beta, c0g = c^/beta; growth: V/scale = b1 X+gg Y
static int geom(int chart,V u,V v,V w,Hole&o){V I(1);o.ch=chart;V m; // 0: no hole, 1: ready
  if(chart==1){o.e=u;o.l=v;m=w;o.be=I-u;}
  else if(chart==2){o.be=u;o.nu=w;o.g=v;m=u*w;o.e=I-u;}
  else{o.G=u;o.be=u*v;o.nu=w;if(o.be.lo()>BETA1)return 0;o.be.h=mn(o.be.h,BETA1);m=o.be*w;o.e=I-o.be;}
  if(m.lo()>MU0)return 0;m.h=mn(m.h,MU0);m=nneg(m);setmu(m);
  if(chart==1){o.nu=m/o.be;o.G=(o.l-o.e)/o.be;o.g=o.G/o.be;}else{if(o.nu.lo()>m2.h)return 0;if(chart==2)o.G=o.be*o.g;o.l=o.e+o.be*o.G;}
  o.a0=rec(I+V(2)*o.nu/p1);o.K=V(2)*(I-o.nu)/m1-o.G*(o.a0+rho);if(o.K.h<0)return 0;o.K=nneg(o.K);if(o.l.h<=0)return 0;o.l=nneg(o.l);
  o.aG=o.a0*o.G;o.la=o.e*o.l;o.qh=o.be+o.e*o.aG;if(chart==3){o.ag=V(0,INFINITY);o.qg=V(1,INFINITY);}else{o.ag=o.a0*o.g;o.qg=I+o.e*o.ag;if(o.qg.h<=0)return 0;o.qg=nneg(o.qg);}if(o.qh.h<=0)return 0;o.qh=nneg(o.qh);
  o.La=I+o.e-o.e*o.G;if(chart==1)o.La=meet(o.La,(I-o.la)/o.be);if(o.La.h<=0)return 0;o.La=nneg(o.La);o.D=o.La+o.nu;
  o.x1=-(V(2)*o.nu*o.aG/p1);o.xh=V(2)+o.e*o.x1;o.q1=o.aG-I;o.yh=(o.La+o.nu*(I+o.la))/p1;
  o.c1=(o.l*(V(3)*m*o.nu-o.nu-sqr(m1)*o.La)-V(2)*o.nu*o.yh*o.aG)/(p1*o.D);
  o.cb=(o.nu*(V(3)*o.La+V(4)*o.nu-m*o.La)+o.La*(o.nu-V(3)*m*o.nu+sqr(m1)*o.La))/(p1*o.D);o.cg=-(V(2)*o.e*o.nu*o.yh*o.a0/(p1*o.D));o.c=meet(I+o.e*o.c1,o.be*o.cb+o.G*o.cg);if(chart<3)o.c0g=o.cb+o.g*o.cg;
  o.zt=o.yh*(I+o.nu*(V(2)*o.aG/p1-o.be*o.l)/o.D);V B=V(2)*b-I-o.nu*o.la/o.D;if(chart==3)B.h=INFINITY;else B=B+V(2)*o.e*o.ag*o.nu/(p1*o.D);o.B0=B;
  o.gp=nneg(o.ag);o.g1=rec(I+o.e*o.gp);o.gr=o.gp*o.g1;o.i0=o.gp/(I+root(I+o.e*o.gp));o.th1=p1/(I+o.nu);
  if(chart==1){o.b1=o.be;o.gg=o.G;}else if(chart==2){o.b1=I;o.gg=o.g;}else{o.b1=v;o.gg=I;}return 1;}
static void barrier(Hole&o,double w){o.w=w;o.cp=o.zt-V(w)*o.K;}   // c' = e beta c_p, ze(1) = w k1
struct Ans{bool out=false,sh=false,sz=false,neg=false;V vs2h,vsah,vs2z,vsaz,vW;};
static const int SH=1,SZ=2,SW=4,GR=8;static double REQ=0;
struct Cell{V s,m0,mm,L,A,H,phi,Lr,LrW;double N;};                  // Lr = (L-la)/beta, LrW = Lr/(e+L), N: lower bound of Lr/(nu(e+L))
static bool vertexh(const Hole&o,const V&T,const V&s,const V&m0,const V&mm,const V&A1,const V&p){if((V(2)*p1*m0-p3*(V(1)+o.e*o.i0)).h<=0)return true;
  V q=T*A1+m1*sqr(T)*o.nu+p*(V(2)*o.be*sqr(m0)+m1*m0*T+p4*mm/(V(2)*(o.nu+s)))-o.be*(V(2)*p1*m0-p3);return ge0(q);}
static Ans far(const Hole&o,const Cell&c,int ask){Ans r;V I(1),e=o.e,s=c.s,m0=c.m0,mm=c.mm,A=c.A,H=c.H,L=c.L,phi=c.phi;V f=phi-o.xh*s+o.qh*sqr(s);if(f.h<0){r.out=true;return r;}f=nneg(f);
  phi.m=mn(phi.m,-(o.xh*s-o.qh*sqr(s)).lo());if(phi.h<phi.lo()){r.out=true;return r;} // f >= 0
  V ns=o.nu+s,A1=p4*mm+V(4)*mu*m0,co=V(2)*p1*m0-p3,v=I-s,h=e+o.be*v,Wt=e+L;
  if(ask&SH){V T=e/(I+o.nu),M=A+H*(o.x1*o.be*s-o.be*o.aG*sqr(s)),pp=o.th1*v,eps=(M-H*(ns/(I+o.nu))*(h+pp))/f;r.vs2h=H*A1/(I+o.nu)+o.nu*m1*H*e/sqr(I+o.nu)+eps*co-p3*o.i0*H*sqr(pp)/f;
    {V cf=co/f,n1=I+o.nu,b1=V(4)*o.be*m0+m1*e/n1-(h+pp)*cf,b2=p4-ns*(h+pp)*cf+n1*ns*o.be*(o.x1-o.aG*s)*cf;V c0=H/n1*(o.nu*b1+mm*b2);r.vs2h=meet(r.vs2h,c0+A*cf-p3*o.i0*H*sqr(pp)/f); // the same number, terms collected by nu and m1
      if(o.ch==1){double lo1=INFINITY;if(o.G.h>=0){V Gp=nneg(o.G),c1=o.be*co-p3*o.a0*sqr(pp)/(o.be*(I+root(I+e*o.gp)));lo1=mn(lo1,(H/f*(e*co+Gp*c1)).lo());}if(o.G.lo()<0)lo1=mn(lo1,(H/f*(o.l*co)).lo());V c3=c0+o.be*c.LrW*cf;r.vs2h.m=mn(r.vs2h.m,-(V(c3.lo())+V(lo1)).lo());}} // l = e+beta G, A = l H+beta LrW
    V u=v*o.K*H-c.LrW+H*o.l*zf*o.nu*v,u2=u+sqr(v)*H*o.aG;r.vsah=V(mn(u.lo(),u2.lo()),mn(u.h,u2.h));r.sh=f.lo()>0&&r.vs2h.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsah)&&vertexh(o,T,s,m0,mm,A1,pp);if(r.sh&&ask==SH)return r;}
  bool gro=ask&GR;if(!(ask&(SZ|SW|GR)))return r;V cp=gro?V(0):o.cp,L2=V(2)*L/p1,D3=o.xh-o.qh*s-o.c-e*cp*s,y=phi+o.nu*L2,ze=y-s*(o.c+e*cp*s);if(D3.lo()>=0)ze.m=mn(ze.m,-(o.nu*L2+s*D3).lo());if(!(ze.lo()>0||(D3.lo()>0&&L.lo()>0)))return r;ze=nneg(ze); // true value > 0
  if(ask&SZ){V k=o.nu/ze,sz=s/ze;if(D3.lo()>=0&&L.lo()>0)k=meet(k,V(0,rec(L2).h));if(D3.lo()>0)sz=meet(sz,V(0,rec(D3).h));if(m0.lo()>0)sz=meet(sz,k*(mm/m0));
    V in=o.x1-o.aG*s-o.c1*h-cp*s*h,Nn=A*(V(2)*m0/p1+b*mm)+H*mm*in,zz=o.be*ze,TU=Wt*Nn,ab=A*b+H*o.be*s*(o.c1+cp*s),Nm=A*(V(2)*k/p1+b*sz)+H*sz*in,ez=ab-Nm,p=meet(f/ze,V(0,INFINITY)),q=I-sz*D3;
    V v1=Nn*A1+m1*Wt*sqr(Nn)*k+ez*co-p3*o.i0*H*p,v2=Nn*A1+ab*co-p3*o.i0*H*q-(A*b+H*in)*sz*co+k*(m1*Wt*sqr(Nn)-V(2)*A*co/p1+p3*o.i0*H*L2);r.vs2z=meet(v1,v2);
    r.vsaz=o.g1*(Wt*sqr(Nn)+V(2)*Nn*zz)-sqr(zz)*H*o.gr-zz*ez;
    bool vt=true;if((V(2)*p1*m0-p3*(I+e*o.i0)).h>0){V Qa=V(2)*o.be*sqr(m0)*ze+m1*m0*TU,rest=o.be*ze*(V(2)*p1*m0-p3);double Qb=(p*(p4*mm*ze/(V(2)*ns))).lo();if(!(Qb>0))Qb=0;V a=TU*A1+m1*sqr(TU)*k+p*Qa-rest,a2=TU*A1+Qa*q+k*(m1*sqr(TU)-L2*Qa)-rest;vt=(V(mx(a.lo(),a2.lo()))+V(Qb)).lo()>=0;}
    r.sz=(zz.lo()>0?gt0(zz+TU):TU.lo()>0||gt0(zz+TU))&&r.vs2z.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsaz)&&vt;}
  if(ask&(SW|GR)){V bp=b*m1*phi,B=bp+o.nu*o.B0;double t=-INFINITY;if(B.lo()>=0)t=(V(c.N)*V(B.lo())).lo();if(bp.lo()>=0)t=mx(t,(V(c.N)*V(bp.lo())+c.LrW*V(o.B0.lo())).lo());if(!(t>=0))return r; // B >= 0 must be shown here
    double T=(V(2)*V(sqr(m0).lo())*V(t)).lo();                       // T <= 2 m0^2 (Lr/nu) B/(e+L)
    V C2=p1*o.c-m1*o.xh+V(2)*((V(3)-V(2)*mu)*L-V(2)*mu),C3=V(2)*o.nu*m1*o.qh+m1*o.xh-p1*m2*o.c,He=rec(Wt);
    if(gro){V X=He*mm*(m0*(o.cb*C2+y*(V(2)*o.xh-(V(3)-mu)))+mm*(o.cb*C3-p1*y))-V(T),Y=He*mm*(m0*(o.cg*C2-(V(3)-mu)*e*o.a0*y)+mm*(o.cg*C3-p1*e*o.a0*y));r.vW=o.b1*X+o.gg*Y;if(o.ch==3)r.vW.m=INFINITY;
      bool ys=C2.lo()>=0&&C3.lo()>=0&&y.lo()>=0&&o.cg.h<=0&&o.gg.lo()>=0;r.neg=(ys&&X.h<=0)||r.vW.h<=0||(ys&&(o.b1*X).h+(o.gg*Y).h<=0);return r;}
    V Z3=V(2)*o.nu*p1*o.c+o.nu*(V(6)-V(8)*mu)-(I+V(5)*mu-V(4)*sqr(mu))*phi,W4=o.nu*(p1*e*cp+m1*o.qh)+V(2)*m1*o.xh-V(2)*p1*m2*o.c,W5=-(p1*m2*e*cp+m1*o.qh); // W4, W5 without the factor e c_p
    if(o.ch==1){V F2=V(2)*(V(3)-V(2)*mu)*o.c-m1/o.be,F3=m1*o.qh/o.be,E2=p1*(rec(o.be)-o.c1)+o.c*(p1*o.c1-m1*o.x1)+y*(V(2)*o.be*o.x1-V(4)-(V(3)-mu)*o.q1)-cp*(V(2)*o.nu+(V(3)-mu)*phi),
        E3=p1*(o.c1-(I+o.q1)/o.be)+o.c*(V(2)*m1*(o.nu*o.qh+mu*o.q1)+m1*o.x1-p1*m2*o.c1)+cp*(Z3+s*(W4+s*W5));r.vW=mm*(m0*(H*E2+A*F2)+mm*(H*E3+A*F3))-V((V(o.be.lo())*V(T)).lo());r.neg=le0(r.vW);}
    else{V XG=He*mm*(m0*(o.c0g*C2+y*(V(2)*o.xh-(V(3)-mu)*o.qg))+mm*(o.c0g*C3-p1*o.qg*y))-V(T),Zp=e*He*mm*(mm*(Z3+s*(W4+s*W5))-m0*(V(2)*o.nu+(V(3)-mu)*phi));r.vW=o.be*XG+cp*Zp;bool zn=Zp.h<=0;if(!zn&&m0.lo()>0)zn=(mm*(V(2)*p1*o.c+V(6)-V(8)*mu+mm/m0*(W4+s*W5))-V(2)*m0).h<=0&&phi.lo()>=0; // Zp <= 0, terms collected by nu and phi
      r.neg=le0(r.vW)||(XG.h<=0&&zn&&cp.lo()>=0);}}
  return r;}
static Ans near(const Hole&o,V v,V R,V al,V ae,int ask){Ans r;V I(1),e=o.e,s=I-v,an=nneg(I-al),zh=zf*o.nu,zR=zh*R,rv=zh*(I+v*R),F=o.qh-o.la*zR,Dn=al+an*F;if(Dn.h<0){r.out=true;return r;}Dn=nneg(Dn);
  V ns=o.nu+s,m0=V((V(o.nu.lo())/(V(o.nu.lo())+V(s.h))).lo(),(V(o.nu.h)/(V(o.nu.h)+V(s.lo()))).h),mm=I-m0,A1=p4*mm+V(4)*mu*m0,co=V(2)*p1*m0-p3;
  if(ask&SH){V T=e/(I+o.nu),X=(o.th1+o.be)/(I+o.nu)-o.be*o.aG+o.l*o.be*zR,eps=(an*X-o.be*ae)/Dn;r.vs2h=A1/(I+o.nu)+o.nu*m1*e/sqr(I+o.nu)+eps*co-p3*o.i0*sqr(o.th1)*an/Dn;
    V u=ae-an*o.l*zR,u2=u+an*o.aG;r.vsah=V(mn(u.lo(),u2.lo()),mn(u.h,u2.h));r.sh=r.vs2h.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsah)&&vertexh(o,T,s,m0,mm,A1,o.th1*v);if(r.sh&&ask==SH)return r;}
  if(!(ask&(SZ|SW)))return r;V w(o.w),Bl=b*o.l,zs=o.c1+o.cp*(V(2)-v)-Bl*rv,z2=I+e*zs,Zn=w*al+an*z2;if(Zn.lo()<=0)return r;
  if(ask&SZ){V Phi=o.be*o.c1-o.aG+o.be*o.cp*(V(2)-v)-o.be*Bl*rv+o.l*zR,P=I+((w*o.be-I)*v*ae+an*v*Phi)/Zn,T=e*P/ns,Psi=o.aG-o.l*zR-o.be*zs*(V(2)+e*zs),Zq=sqr(Zn),eps=(an*ae*(I-V(2)*w*o.be*z2)-o.be*sqr(w)*al*ae+sqr(an)*Psi)/Zq,bE=an*Dn/Zq,Tb=P/ns;
    r.vs2z=Tb*A1+o.nu*m1*e*sqr(Tb)+eps*co-p3*o.i0*bE;r.vsaz=o.g1*(V(2)*o.be*Tb+e*sqr(Tb))-o.be*eps-sqr(o.be)*o.gr;r.sz=gt0(o.be+T)&&r.vs2z.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsaz)&&vertexh(o,T,s,m0,mm,A1,v*Dn/Zn);}
  if(ask&SW){V k=p1*(o.nu-m2*s),kk=m1*(s-o.nu),J=m1*(V(4)*o.qh-o.xh-V(2)*o.qh*v)-V(2)*mu*o.la*rv,Lm=o.l*(I+o.be*v*rv),Hh=m1*s*(o.c+V(2)*e*o.cp*s)+V(2)*o.nu*(I-b*e*Lm);
    V Pq=k*sqr(w)+ns*w*m1+v*w*kk,Rq=V(2)*w*z2*k+v*kk*(z2+w*F)+ns*(w*J+m1*z2-Hh),Fs=o.q1-o.l*zR,Js=m1*((V(4)-V(2)*v)*o.q1-o.x1)-V(2)*mu*o.l*rv,Hs=m1*s*(o.c1+V(2)*o.cp*s)+V(2)*o.nu*(I-b*Lm);
    V Ce=k*zs*(I+z2)+p1*o.nu+v*(kk*(Fs*z2+zs)-m1*o.nu)+ns*(zs*J+Js-Fs*Hh-Hs)+o.nu*(m1*s-V(2)*mu);if(e.lo()>.3)Ce=meet(Ce,(k*sqr(z2)+v*kk*F*z2+ns*(z2*J-F*Hh))/e);
    r.vW=ae*(al*Pq+an*Rq)+sqr(an)*Ce;r.neg=le0(r.vW);}
  return r;}
// ---------- position, from the hole outwards. kinds: 0 al from 1 to 0 with ae >= M; 1 ae from M down; 2 v from v0 to 1/2; 3 s from a down to S1; 4 m0 up to MA (s <= S1);
//            5 tail (m0 >= MA), chart 1: L <= L1, A from 0 to 1; 6 tail, chart 1: L from L1 to 1; 7 tail, charts 2, 3: phi = (1-L)/beta down to 0
struct Piece{int k;double a,b;};struct Range{vector<Piece> p;double v0,M,aemin;};static const double L1=0.05;
static double SKIP=0;static bool fired=false;static long gaps=0,ncell=0;
static bool sposition(const Hole&o,const V&s,double Ylo,const V&nY,Cell&c){ // nY = nu ln(1/s); sets everything from s, m0, m1
  V I(1),zY=zf*nY;double xh=(o.be*zY).h;if(!(xh<20))xh=20;V x(mn(mx((o.be*zY).lo(),0),20),mx(xh,0)); // phi1 grows, so a smaller x gives a lower bound
  bool cut=(o.be*zY).h>20;V P=Phi1(x);if(cut)P.h=INFINITY;V Lr=nneg(o.la*zY*P);Lr.h=mn(Lr.h,o.La.h);if(Lr.lo()>Lr.h)return false;c.phi=o.La-Lr;if(c.phi.h<0)return false;c.phi=nneg(c.phi);
  V E=I+x*P;if(cut)E.h=INFINITY;c.L=meet(meet(nneg(o.la*E),nneg(I-o.be*c.phi)),V(0,1));if(c.L.lo()>c.L.h)return false;V q=nneg(o.l*E);c.A=V((V(q.lo())/(I+V(q.lo()))).lo(),q.h<INFINITY?(V(q.h)/(I+V(q.h))).h:1);c.H=V(q.h<INFINITY?rec(I+V(q.h)).lo():0,rec(I+V(q.lo())).h);
  V lH=nneg(o.l*c.H);c.LrW=meet(nneg(lH*zY*P),nneg(Lr/(o.e+c.L)));c.Lr=Lr;c.N=(V(lH.lo())*V(zf.lo())*V(mx(Ylo,0))*V(mx(P.lo(),1))).lo();c.s=s;return true;}
static bool mkcell(const Hole&o,int k,double lo,double hi,Cell&c){V I(1);double nl=mx(o.nu.lo(),0),nh=o.nu.h;
  if(k==3){V s(lo,hi);double yl=mx((-Ln(hi)).lo(),0),yh=(-Ln(lo)).h;c.m0=V((V(nl)/(V(nl)+V(hi))).lo(),(V(nh)/(V(nh)+V(lo))).h);c.mm=nneg(I-c.m0);return sposition(o,s,yl,nneg(o.nu*V(yl,yh)),c);}
  if(k==4){double rl=((I-V(hi))/V(hi)).lo(),rh=lo>0?((I-V(lo))/V(lo)).h:INFINITY;double sl=(V(nl)*V(rl)).lo(),sh=mn(S1,(V(nh)*V(rh)).h);if(sl>sh)return false;c.m0=V(lo,hi);c.mm=nneg(I-c.m0);
    double yl=mx((-Ln(sh)).lo(),0);V nY=nneg(xl(nl,nh)-o.nu*V(rh<INFINITY?Ln(rl).lo():Ln(rl).lo(),rh<INFINITY?Ln(rh).h:INFINITY));nY.m=mn(nY.m,-(V(nl)*V(yl)).lo());if(nY.h<nY.lo())return false;return sposition(o,V(mx(sl,0),sh),yl,nY,c);}
  // tail: L given; s follows from L = lambda s^(-2/N)
  double uT=((I-V(MA))/V(MA)).h,kk=0;V Am(0,1);
  if(k==5){c.A=V(lo,hi);double al=(V(o.l.lo())/(I+V(o.l.lo()))).lo();if(hi<al)return false;c.A.m=mn(c.A.m,-al);c.H=nneg(I-c.A);c.L=V(0,L1);if(hi<1)c.L.h=mn(c.L.h,(o.e*V(hi)/(I-V(hi))).h);c.L.m=mn(c.L.m,-o.la.lo());if(c.L.lo()>c.L.h)return false;c.phi=nneg((I-c.L)/o.be);}
  else if(k==6){c.L=V(lo,hi);if(o.la.lo()>hi)return false;c.L.m=mn(c.L.m,-o.la.lo());c.A=V((V(c.L.lo())/(V(o.e.h)+V(c.L.lo()))).lo(),(V(hi)/(V(o.e.lo())+V(hi))).h);c.A=meet(c.A,V(0,1));c.H=nneg(I-c.A);c.phi=nneg((I-c.L)/o.be);}
  else{c.phi=V(lo,hi);if(lo>o.La.h)return false;c.L=meet(nneg(I-o.be*c.phi),V(0,1));c.A=meet(c.L/(o.e+c.L),V(0,1));c.H=nneg(I-c.A);}
  c.Lr=nneg(o.La-c.phi);if(k==7)c.LrW=nneg(c.Lr/(o.e+c.L));else{c.LrW=nneg((c.A-o.l*c.H)/o.be);c.LrW=meet(c.LrW,nneg(c.Lr/(o.e+c.L)));if(c.LrW.h<c.LrW.lo())return false;}
  {double st=(V(nh)*V(uT)).h,y0=st>0&&st<1?mx((-Ln(st)).lo(),0):0,lm=(V(o.la.lo())*V(zf.lo())*V(nl)*V(y0)).lo();if(lm>c.Lr.h)return false;c.Lr.m=mn(c.Lr.m,-lm);} // s <= nu (1-MA)/MA and Lr >= lambda (2/(1-mu)) nu ln(1/s): otherwise L > 1
  kk=(V(m1.lo())*V(c.Lr.lo())/V(2)).lo();double q=1;if(o.la.h>0)q=mx(q,(V(c.L.lo())/V(o.la.h)).lo());if(k!=7&&c.H.h>0&&o.l.h>0)q=mx(q,(V(c.A.lo())/(V(c.H.h)*V(o.l.h))).lo());if(q>1e300)q=1e300;if(q>1)kk=mx(kk,(V(m1.lo())*V(Ln(q).lo())/(V(2)*V(o.be.h))).lo()); // Y >= kk/nu
  double uh=uT;if(kk>0&&nh>0){double ns=mn(mx(kk,nl),nh);if(ns>0)uh=mn(uh,(V(expneg((V(kk)/V(ns)).lo()))/V(ns)).h);} // s/nu <= max of exp(-kk/nu)/nu
  c.mm=V(0,(V(uh)/(I+V(uh))).h);c.m0=I-c.mm;double sh=mn(1,(V(nh)*V(uh)).h);c.s=V(0,sh);double Yl=mx(0,mx(sh>0?(-Ln(sh)).lo():0,nh>0?(V(kk)/V(nh)).lo():0));
  c.N=(V(nneg(o.l*c.H).lo())*V(zf.lo())*V(Yl)).lo();if(nh>0)c.N=mx(c.N,(V(c.LrW.lo())/V(nh)).lo());return true;}
static Range pieces(const Hole&o,bool gro){Range R;double s0=gro?1:.5;if(!gro){double kh=o.K.h,kl=o.K.lo();R.v0=kl>.6*kh?mn(.02,.04*kl):mn(.06,8*kh);if(R.v0<=0)R.v0=1e-3;R.aemin=(V(kl)/(o.e*V(kh)+V(R.v0))).lo();double top=o.e.lo()>0?rec(o.e).h:INFINITY,l0=mx(R.aemin,0);R.M=mx(6,3*l0);
    if(top>R.M)R.p.push_back({0,1,0});else R.M=mx(top,l0);R.p.push_back({1,R.M,l0});R.p.push_back({2,R.v0,.5});}
  R.p.push_back({3,s0,S1});double nl=mx(o.nu.lo(),0),ma=(V(nl)/(V(nl)+V(S1))).lo();ma=mn(mx(ma,0),MA);R.p.push_back({4,ma,MA});if(o.ch==1){R.p.push_back({5,0,1});R.p.push_back({6,L1,1});}else R.p.push_back({7,o.La.h,0});return R;}
struct Need{bool gro,bar,broken;double front;};
static inline void take(Need&S,double a,double c){if(a!=S.front)S.broken=true;S.front=c;}
static Ans cell(const Hole&o,const Range&R,int k,double a,double c,int ask){ncell++;double lo=mn(a,c),hi=mx(a,c);Ans x;
  if(k<=2){V v,al,ae;if(k==2){v=V(lo,hi);V kl(o.K.lo()),kh(o.K.h);ae=V((kl/(o.e*kl+V(hi))).lo(),(kh/(o.e*kh+V(lo))).h);al=meet(nneg(o.e*ae),V(0,1));}
    else{v=V(0,R.v0);if(k==0){al=V(lo,hi);ae=V(R.M,o.e.lo()>0?(V(hi)/o.e).h:INFINITY);if(o.e.h>0)ae.m=mn(ae.m,-(V(lo)/o.e).lo());if(ae.h<ae.lo()){x.out=true;return x;}}else{ae=V(lo,hi);V q=nneg(o.e*ae);if(q.lo()>1){x.out=true;return x;}al=meet(q,V(0,1));}}
    return near(o,v,V(Rc(v.lo()).lo(),Rc(v.h).h),al,ae,ask);}
  Cell q;if(!mkcell(o,k,lo,hi,q)){x.out=true;return x;}return far(o,q,ask);}
static bool run(const Hole&o,const Range&R,Need&S,int k,double a,double c,int dep){Ans r;
  if(S.gro){r=cell(o,R,k,a,c,GR);if(r.out||r.neg){take(S,a,c);return true;}}
  else if(!S.bar){r=cell(o,R,k,a,c,SH);if(r.out||r.sh){take(S,a,c);return true;}}
  else{r=cell(o,R,k,a,c,SH|SZ|SW);if(r.out||(r.neg&&(r.sz||r.sh))){take(S,a,c);return true;}}
  if(dep==0){if(!S.gro&&!S.bar){S.bar=true;return run(o,R,S,k,a,c,3);}return false;}
  double l=mn(a,c),h=mx(a,c),m=(k>=1&&k<=3)&&l>0&&h>4*l?std::sqrt(l*h):.5*(a+c),mm=m;if(SKIP==9&&k>=2&&k<=4){mm=m*(1-1e-9);fired=true;} // control: gap between two halves
  return run(o,R,S,k,a,m,dep-1)&&run(o,R,S,k,mm,c,dep-1);}
static bool range(const Hole&o,bool gro){Range R=pieces(o,gro);Need S;S.gro=gro;S.bar=false;S.broken=false;S.front=0;bool j=true;
  // the pieces must join: 0|1 at ae = M, 1|2 at v = v0, 2|3 at s = 1/2, 3|4 at s = S1, 4|tail at m0 = MA, 5|6 at L = L1
  for(size_t i=0;i<R.p.size();i++){const Piece&q=R.p[i];if(i)j=j&&(q.k==R.p[i-1].k+1||(q.k==7&&R.p[i-1].k==4));if(q.k==0)j=j&&q.a==1&&q.b==0;if(q.k==1)j=j&&q.a==R.M&&q.b<=mx(R.aemin,0)&&q.b>=0;if(q.k==2)j=j&&q.a==R.v0&&q.b==.5;if(q.k==3)j=j&&q.a==(gro?1:.5)&&q.b==S1;
    if(q.k==4)j=j&&(V(q.a)*(V(mx(o.nu.lo(),0))+V(S1))-V(mx(o.nu.lo(),0))).lo()<=0&&q.b==MA;if(q.k==5)j=j&&q.a==0&&q.b==1;if(q.k==6)j=j&&q.a==L1&&q.b==1;if(q.k==7)j=j&&q.a==o.La.h&&q.b==0;}
  int f=R.p[0].k,l=R.p.back().k;j=j&&(gro?f==3:f==0||(f==1&&o.e.lo()>0&&R.M>=rec(o.e).h))&&(o.ch==1?l==6:l==7);if(!j){gaps++;return false;}
  for(auto&q:R.p){S.front=q.a;double c=q.b;if(q.a==q.b)continue;if(SKIP==q.k+1)c=c+(q.a-c)*1e-7;if(!run(o,R,S,q.k,q.a,c,q.k==3||q.k==4?11:9))return false;if(S.broken||S.front!=q.b){gaps++;return false;}}return true;}
// ---------- decision for one box: 1 no hole, 2 (S), 3 W <= 0 everywhere, 0 open
static long cnt[4];static const double WS[]={.55,.25,.75,-.4};
static double usedw=0; // the barrier that closed the last box
static int decide(int ch,V u,V v,V w){Hole o;if(!geom(ch,u,v,w,o))return 1;if(ch<3)for(int i=0;i<4;i++){barrier(o,WS[i]);usedw=WS[i];if(range(o,false))return 2;if(i==1&&(u.h-u.lo()>.03||v.h-v.lo()>.1))break;}
  if((ch>1||u.lo()>.4)&&o.G.h>0){if(range(o,true))return 3;}return 0;}
struct HB{double x[6];double w;};static double W1=1.4,W3=.25;
static double wid(int ch,const HB&q,int d){double D=q.x[2*d+1]-q.x[2*d];if(ch==1)return d==0?D/mx(1-q.x[1],.01)*W1:d==1?D:D/MU0*W3;if(ch==2)return d==0?D/BETA1*.6:d==1?D*.12:D*1.2;return d==0?D:d==1?D*GM*.4:D*1.2;}
static bool rootbox(int ch,HB q,long lim,long&closed,long&open,double loss=0){vector<HB> st(1,q);double area=0;long k=0;bool ok=true;while(!st.empty()){if(++k>lim){open+=st.size();HB y=st.back();printf("  stopped at [%.8g %.8g] [%.8g %.8g] [%.8g %.8g]\n",y.x[0],y.x[1],y.x[2],y.x[3],y.x[4],y.x[5]);return false;}
    HB x=st.back();st.pop_back();int r=decide(ch,V(x.x[0],x.x[1]),V(x.x[2],x.x[3]),V(x.x[4],x.x[5]));if(r){cnt[r]++;closed++;if(loss>0)loss=0;else area+=x.w;continue;}
    int d=0;for(int i=1;i<3;i++)if(wid(ch,x,i)>wid(ch,x,d))d=i;if(wid(ch,x,d)<2e-6){open++;ok=false;if(open<=6)printf("  open [%.9g %.9g] [%.9g %.9g] [%.9g %.9g]\n",x.x[0],x.x[1],x.x[2],x.x[3],x.x[4],x.x[5]);continue;}
    double m=.5*(x.x[2*d]+x.x[2*d+1]);HB a=x,b2=x;a.x[2*d+1]=m;b2.x[2*d]=m;a.w=b2.w=x.w/2;st.push_back(b2);st.push_back(a);}return ok&&area==1;}
// ---------- tests against the definitions, for integers n (double precision)
static double rn(){return rand()/(RAND_MAX+1.0);}
// a hole with n = NMIN lies on the edge mu = 1/NMIN; its coordinates are not machine numbers, so the test box is a little wider than one rounding step
static int selftest(int seed){int bad=0;long k=0,wide=0;srand(seed);for(int it=0;it<9000;it++){int n=it%3==0?NMIN:it%3==1?200:1000,N=n-1;double m=1./n;int ch=1+(it/3)%3;double be,e,G,nu;if(ch==1){e=.65*rn();if(rn()<.3)e=pow(10,-3*rn())*.6;be=1-e;}else{be=mn(.35,(1.05+pow(rn(),3)*n*.35)/n);e=1-be;}nu=m/be;if(nu>=1-2*m)continue;double a0=1/(1+2*nu/(1+m)),rh=(1+m)/(1-m),Gm=2*(1-nu)/((1-m)*(a0+rh));
    if(ch==1)G=-e/be+(Gm+e/be)*rn();else if(ch==2)G=be*mn(-1/(e*a0)+(16+1/(e*a0))*rn()*rn(),Gm/be);else{G=16*be+(Gm-16*be)*rn();if(G<=16*be)continue;}double l=e+be*G,th=2/((n+1)*be),la=e*l,de=(la-e*e)/(1+th),q=be*be+de,x=2*be-de*th,bb=N/(n+1.),y0=1-bb*la,c=y0*(n*x-N*be*(1+la))/(n+1-n*la),k1=1-q-la*(n+1.)/N,w=rn()*.8;if(la<1e-9||q<=1e-12||k1<=0)continue;
    Hole o;double u1=ch==1?e:ch==2?be:G,u2=ch==1?l:ch==2?G/be:be/G,u3=ch==1?m:nu;double wd=it%5==0?1e-3:0;auto box=[&](double z,double d){double s=mx(fabs(z),1e-3)*d;return V(mx(z-s*(.5+.5*rn()),z>=0?0:z-2*s),z+s*(.5+.5*rn()));};V U=box(u1,wd+2e-15),VV=box(u2,wd+2e-15),WW=ch==1&&it%10==0?V(0,MU0):box(u3,wd+2e-15);if(ch==1&&WW.h>MU0)WW.h=MU0;if(!geom(ch,U,VV,WW,o)){bad++;printf("box refused\n");continue;}barrier(o,w);
    double Kk=k1/(e*be),v,s;int kind=(it/9)%4;Ans a,gr;bool nr=kind==0;double phiv=0;if(nr){v=.5*rn();s=1-v;}else if(kind==1)s=.1+.4*rn();else if(kind==2){double m0=nu/(nu+.1)+(.98-nu/(nu+.1))*rn();if(m0<=nu/(nu+.1)||m0>=.98)continue;s=nu*(1-m0)/m0;}else s=nu*.02*pow(10,-30*rn()*rn());v=1-s;double r2=exp(-2./N*log(s)),L=la*r2,f=-expm1(-2./N*log(s))*la+(1-la)-x*s+q*s*s;double Kx=2*(1-nu)/(1-m)-G*(a0+rh),kx=e*be*Kx,rr=expm1(-2./N*log(s));if(nr)f=v*(kx+v*q)-la*(rr-2*v/N);if(L>=1||f<=1e-6*be*v)continue; // near the hole 1-L-xs+qs^2 loses its digits, this form does not
    double cpv=0,sg=1+n*be*s,h=1-be*s,ih=mx(1,sqrt(q)/be),L_r=la*expm1(-2./N*log(s))/be;phiv=(1-la)/be-L_r;(void)cpv;
    if(nr){double t=1e-15;a=near(o,V(v),Rc(v),meet(nneg(V(o.e)*V(o.K)/(V(o.e)*V(o.K)+V(v))),V(0,1)),nneg(V(mx(o.K.lo(),0),o.K.h)/(o.e*V(mx(o.K.lo(),0),o.K.h)+V(v))),SH|SZ|SW);(void)t;}
    else{Cell cc;int kd=kind==1?3:kind==2?4:ch==1?(L<=.05?5:6):7;double A=L/(e+L),p0=kd==3?s:kd==4?nu/(nu+s):kd==5?A:kd==6?L:phiv,d=1e-13*mx(p0,1e-3),lo=p0-d,hi=p0+d;if(kd==5&&hi>1)hi=1;if(kd==6){lo=mx(lo,.05);hi=mn(hi,1);}if(!mkcell(o,kd,lo,hi,cc)){bad++;if(bad<9)printf("cell refused kind %d chart %d n %d\n",kd,ch,n);continue;}a=far(o,cc,SH|SZ|SW);if(ch!=1||e>.4)gr=far(o,cc,GR);
      k++;if(!(cc.L.lo()<=L*(1+1e-9)&&cc.L.h>=L*(1-1e-9)&&cc.m0.lo()<=nu/(nu+s)+1e-12&&cc.m0.h>=nu/(nu+s)-1e-12&&cc.s.lo()<=s*(1+1e-9)&&cc.s.h>=s*(1-1e-9)&&cc.N<=L_r/nu/(e+L)*(1+1e-9)+1e-9&&cc.LrW.lo()<=L_r/(e+L)+1e-9&&cc.LrW.h>=L_r/(e+L)-1e-9)){if(bad++<9)printf("cell kind %d chart %d n %d s %g: L %g [%g,%g] N %g %g\n",kd,ch,n,s,L,cc.L.lo(),cc.L.h,L_r/nu/(e+L),cc.N);}}
    if(a.out){if(bad++<9)printf("point called outside, kind %d chart %d\n",kind,ch);continue;}
    double z0=y0-c,cp=z0-w*(nr?kx:k1),wt=nr?be/e:be/(e+L);for(int j=0;j<2;j++){double ze=nr?w*kx+v*c+cp*v*(2-v)-bb*la*rr:1-bb*L-c*s-cp*s*s;if(j&&(ze<1e-3*be||a.vsaz.m==0))continue;double t=j?n*(h-f/ze)/sg:e/(be+m),p=h-sg*t/n,E=p*p/f,g=1/(ih*sg);double S2=(g*((n+1.)*(n+1)*(1-p)-N/sg*p*(n+1-n*p)+2*(n+1)*E)-(n+3)*E)*ih/n,SA=pow((1+t)/ih,2)-E;
      double c2=S2*wt*(j&&!nr?ze/be:1);V q2=j?a.vs2z:a.vs2h;double tol=3e-9*(1+wt*(1+E+fabs(t)))*(1+1e-3*n);k++;if(!(q2.lo()-tol<=c2&&c2<=q2.h+tol)){if(bad++<9)printf("S2 j%d kind%d chart%d n%d %g [%g,%g]\n",j,kind,ch,n,c2,q2.lo(),q2.h);}wide+=q2.h-q2.lo()>1e-2*(1+fabs(c2));
      if(j){double ca=SA*(nr?be*be/e:ze*ze/(e+L));k++;double ta=3e-9*(1+(nr?be*be/e:ze*ze/(e+L))*(1+t*t+E))*(1+1e-3*n);if(!(a.vsaz.lo()-ta<=ca&&ca<=a.vsaz.h+ta)){if(bad++<9)printf("SA kind%d chart%d n%d %g [%g,%g]\n",kind,ch,n,ca,a.vsaz.lo(),a.vsaz.h);}}}
    for(int j=0;j<2;j++){if(j&&(nr||!(gr.vW.h||gr.vW.m)))continue;double cc=j?0:cp,ze=nr?w*kx+v*c+cp*v*(2-v)-bb*la*rr:1-bb*L-c*s-cc*s*s,rf=nr?N*(kx+v*(4*q-x-2*q*v))-2*la*rr:-2*L+N*x*s-2.*N*q*s*s,rz=-2*bb*L+N*c*s+2.*N*cc*s*s;double t1=(n+1)*(1-(n-2)*be*s)*ze*ze,t2=sg*(rf*ze-f*rz-N*f*ze-2*f),t3=2.*N*n*be*s*f*ze,W=t1+t2+t3,err=1e-13*(fabs(t1)+fabs(t2)+fabs(t3)+sg*N*ze),sc=nr?m*m/be/(be*be*e*pow(e*Kk+v,2)):m*m/be/(s*be*be*pow(nu+s,2)*(e+L));if(!nr&&ch!=1&&!j)sc*=1;if(j)sc*=ch==1?1:ch==2?1/be:1/G;
      if(!j&&a.vW.h==0&&a.vW.m==0)continue;if(!j&&!nr&&ch==1)sc*=1;k++;double cw=W*sc,tw=err*sc+1e-9;V q3=j?gr.vW:a.vW;if(!(cw<=q3.h+tw)){if(bad++<9)printf("W upper bound j%d kind%d chart%d n%d %g [%g,%g] tol %g\n",j,kind,ch,n,cw,q3.lo(),q3.h,tw);}}}
  if(bad||seed==4)printf("self-test: %ld comparisons, %ld with a wide interval, %d failed\n",k,wide,bad);return bad||k<15000;}
static int functions(){long bad=0;srand(3);for(int i=0;i<20000;i++){double x=exp(40*(rn()-.5));V a=Ln(x);double t=log(x);bad+=!(a.lo()<=t+1e-13*(1+fabs(t))&&a.h>=t-1e-13*(1+fabs(t))&&a.h-a.lo()<1e-13*(1+fabs(t)));V s0=Ln(x)+Ln(3.0)-Ln(3*x);bad+=!(s0.lo()<=1e-15&&s0.h>=-1e-15);double y=20*rn();V p=Phi1(V(y));double u=expm1(y)/y;bad+=!(p.lo()<=u*(1+1e-13)&&p.h>=u*(1-1e-13)&&p.h/p.lo()<1+1e-10);double c=60*rn();bad+=!(expneg(c)>=exp(-c)*(1-1e-13)&&expneg(c)<=exp(-c)*(1+1e-6));}printf("logarithm and exponential: 20000 rounds, wrong %ld\n",bad);return bad?1:0;}
static HB rbox(int ch,double w){HB q;double u,v,t;if(ch==1){u=.05+.5*rn();t=MU0*rn();double be=1-u,nu=t/be;v=(u+be*(2*(1-nu)/(1+1.02)))*(.3+.6*rn());}else if(ch==2){u=.01+.3*rn();t=mn(.9,MU0/u)*rn();v=-1+1.8*rn();}else{u=.1+.5*rn();v=rn()/GM;t=.02*rn();}q.x[0]=u;q.x[1]=u+w;q.x[2]=v;q.x[3]=v+w;q.x[4]=t;q.x[5]=t+w*.1;q.w=1;return q;}
static int control(){int res=rounding()|functions();srand(5);for(int ch=1;ch<=3;ch++){int a=0,z=0;for(int i=0;i<40;i++){HB q=rbox(ch,1e-5);V u(q.x[0],q.x[1]),v(q.x[2],q.x[3]),w(q.x[4],q.x[5]);REQ=0;a+=decide(ch,u,v,w)!=0;REQ=ch==2?3/q.x[0]:3;z+=decide(ch,u,v,w)==2;REQ=0;}printf("chart %d: closed %d of 40, with a false lower bound for S_2 %d of 40\n",ch,a,z);if(a<40||z>10)res=1;}
  for(int G=1;G<=9;G++){int tr=0,ac=0;long g0=gaps;srand(6);for(int i=0;i<60;i++){int ch=G==8?2+i%2:G==6||G==7?1:1+i%2;HB q=rbox(ch,1e-6);if(G==1){ch=1;q=rbox(1,1e-6);q.x[0]=0;q.x[1]=1e-7;q.x[2]=.5+.4*rn();q.x[3]=q.x[2]+1e-7;}Hole o;if(!geom(ch,V(q.x[0],q.x[1]),V(q.x[2],q.x[3]),V(q.x[4],q.x[5]),o))continue;bool gro=ch==3;if(!gro)barrier(o,.55);if(!range(o,gro))continue;if(G==1&&pieces(o,gro).p[0].k!=0)continue;SKIP=G;fired=false;bool y=range(o,gro);SKIP=0;if(G==9&&!fired)continue;tr++;ac+=y;}
    printf("gap %d: tried %d, accepted %d, reported %ld\n",G,tr,ac,gaps-g0);if(tr<5||ac||gaps-g0<tr)res=1;}
  {long c=0,p=0;HB q=rbox(1,.01);bool x=rootbox(1,q,4000,c,p),y=rootbox(1,q,4000,c,p,1);printf("one box of holes dropped: complete %d, with the drop %d\n",x,y);if(!x||y)res=1;}
  gaps=0;printf("RESULT control %s\n",res?"FAILED":"OK");return res;}
// ---------- independent test: random holes with real n; the box that was closed around them; the rule that was used there, checked from the definitions in floating point at 260 positions
struct Pt{double n,be,la,q,x,k1,b,c,z0,e;};
static double Ff(const Pt&h,double y){double v=-expm1(-y),rr=expm1(2*y/(h.n-1));return v*(h.k1+2*h.la/(h.n-1))+v*v*h.q-h.la*rr;}
static int stresspoint(const Pt&h,int rule,double w){double n=h.n,N=n-1,m=1/n,yc=0;double hi=N/2*log(1/h.la),lo=1e-9*h.k1;if(!(Ff(h,lo)>0))return -1;for(int i=0;i<200;i++){double t=.5*(lo+hi);(Ff(h,t)>0?lo:hi)=t;}yc=lo;
  double cp=rule==3?0:h.z0-w*h.k1,ih=mx(1,sqrt(h.q)/h.be);bool flag=true;double kk=h.k1/(h.e*h.be),vs=mn(.5,mx(1e-7,1e-3*kk));
  for(int i=0;i<260;i++){double y;if(i<70)y=yc*(1-pow(10,-7+6.7*i/69.));else if(i<190)y=yc*.8*(1-(i-70)/120.);else y=mn(yc*.3,.4)*pow(vs/.4,(i-190)/69.);if(y<=0||y>=yc)continue;
    double s=exp(-y),v=-expm1(-y),rr=expm1(2*y/N),L=h.la*(1+rr),f=Ff(h,y),hh=h.e+h.be*v,sg=1+n*h.be*s,ze=1-h.b*L-h.c*s-cp*s*s;if(f<=0)continue;
    double rf=-2*L+N*h.x*s-2*N*h.q*s*s,rz=-2*h.b*L+N*h.c*s+2*N*cp*s*s,T[6]={(n+1)*ze*ze,-(n+1)*(n-2)*h.be*s*ze*ze,sg*rf*ze,-sg*f*rz,-sg*f*(N*ze+2),2*N*n*h.be*s*f*ze},W=0,M=0;for(double t:T){W+=t;M+=fabs(t);}
    if(W>1e-9*M||ze<=0)flag=false;if(rule==3){if(!flag)return 1;continue;}
    auto S=[&](double p){double t=(hh-p)/(m+h.be*s),E=p*p/f,a[5]={t*((1+4*m-m*m)-(1-m*m)/sg),(m-m*m)*t*t,(E-1)*(2*(1+m)/sg-(1+3*m)),-(1+3*m)*(ih-1)*E,0},S2=0,M2=0;for(double t2:a){S2+=t2;M2+=fabs(t2);}double A=(1+t)*(1+t)/ih/ih;return S2>=-1e-8*M2&&A-E>=-1e-8*(A+E);};
    double ph=(1+m)*h.be/(h.be+m)*v;bool ok=S(ph)&&S(ph*.97)&&S(ph*rn());if(!ok&&flag){double p=f/ze;ok=p<(n+1)/n&&S(p)&&S(p*.97)&&S(p*rn());}if(!ok)return 2;}
  return 0;}
static int stress(int M){long bad=0,tot=0,rl[4]={0,0,0,0};srand(11);for(int it=0;it<M;it++){double m=rn()<.3?MU0*rn():MU0*pow(10,-3*rn()),n=1/m;int ch=1+it%3;double be,e,G,nu;if(ch==1){e=rn()<.3?.65*pow(10,-4*rn()):.65*rn();be=1-e;}else{be=m/(1-2*m)*(1+1e-9)*pow(.35/(m/(1-2*m)),rn()*(rn()<.4?.2:1));if(be>.35)continue;e=1-be;}nu=m/be;if(nu>=1-2*m)continue;
    double a0=1/(1+2*nu/(1+m)),rh=(1+m)/(1-m),Gm=2*(1-nu)/((1-m)*(a0+rh));if(ch==1)G=-e/be+(Gm+e/be)*(rn()<.2?1-pow(10,-4*rn()):rn());else if(ch==2)G=be*mn(-1/(e*a0)+(16+1/(e*a0))*pow(rn(),2),Gm/be);else{if(Gm<=16*be)continue;G=16*be+(Gm-16*be)*rn();}
    double l=e+be*G,K=2*(1-nu)/(1-m)-G*(a0+rh);if(l<=1e-7||K<=1e-9)continue;Pt h;h.n=n;h.be=be;h.e=e;h.la=e*l;h.q=be*(be+e*a0*G);if(h.q<=0)continue;h.x=2*be-e*be*a0*G*2/((n+1)*be);h.k1=e*be*K;h.b=(n-1)/(n+1);double y0=1-h.b*h.la;h.c=y0*(n*h.x-(n-1)*be*(1+h.la))/(n+1-n*h.la);h.z0=y0-h.c;
    double X[3]={ch==1?e:ch==2?be:G,ch==1?l:ch==2?G/be:be/G,ch==1?m:nu},lo[3]={0,ch==2?-5.:0,0},hi[3]={ch==1?.65:ch==2?BETA1:2.04,ch==1?2.:ch==2?16.:1/16.,ch==1?MU0:1};HB q;q.w=1;for(int d=0;d<3;d++){double wd=(hi[d]-lo[d])/16;int i=(int)((X[d]-lo[d])/wd);q.x[2*d]=lo[d]+i*wd;q.x[2*d+1]=q.x[2*d]+wd;}
    int r=0;for(int j=0;j<80&&!r;j++){r=decide(ch,V(q.x[0],q.x[1]),V(q.x[2],q.x[3]),V(q.x[4],q.x[5]));if(!r){int d=0;for(int i=1;i<3;i++)if(wid(ch,q,i)>wid(ch,q,d))d=i;double c=.5*(q.x[2*d]+q.x[2*d+1]);(X[d]<c?q.x[2*d+1]:q.x[2*d])=c;}}
    tot++;rl[r]++;if(r==1){bad++;if(bad<9)printf("  a hole was called no hole: chart %d n %g beta %g G %g\n",ch,n,be,G);continue;}if(r==0){bad++;if(bad<9)printf("  not closed: chart %d n %g beta %g G %g K %g\n",ch,n,be,G,K);continue;}int z=stresspoint(h,r,usedw);if(z>0){bad++;if(bad<9)printf("  rule %d wrong (%d): chart %d n %g beta %g G %g K %g w %g\n",r,z,ch,n,be,G,K,usedw);}}
  // the test must notice a wrong rule: exchange the rules at the same kind of holes
  printf("random holes, real n from %d to %g: %ld, closed by S %ld, by W <= 0 %ld, wrong %ld\n",NMIN,1000/MU0,tot,rl[2],rl[3],bad);long nt=0,fd=0;srand(12);for(int it=0;it<400;it++){double n=NMIN*pow(10,2*rn()),m=1/n,be=.36+.6*rn(),e=1-be,nu=m/be,a0=1/(1+2*nu/(1+m)),rh=(1+m)/(1-m),Gm=2*(1-nu)/((1-m)*(a0+rh)),G=Gm*(rn()<.5?.2:.97),K=2*(1-nu)/(1-m)-G*(a0+rh),l=e+be*G;Pt h;h.n=n;h.be=be;h.e=e;h.la=e*l;h.q=be*(be+e*a0*G);h.x=2*be-e*be*a0*G*2/((n+1)*be);h.k1=e*be*K;h.b=(n-1)/(n+1);double y0=1-h.b*h.la;h.c=y0*(n*h.x-(n-1)*be*(1+h.la))/(n+1-n*h.la);h.z0=y0-h.c;if(G<.5*Gm){nt++;fd+=stresspoint(h,3,0)>0;}}
  printf("W <= 0 claimed at stable holes: %ld, noticed as wrong %ld\nRESULT random holes %s\n",nt,fd,bad||tot<M/2||fd<nt*9/10?"FAILED":"OK");return bad||tot<M/2||fd<nt*9/10;}
int main(int c,char**v){std::fesetround(FE_UPWARD);if(c<2)return 2;string md=v[1];if(getenv("NMIN"))NMIN=atoi(getenv("NMIN"));MU0=rec(V((double)NMIN)).h;if(md=="test"){int b=0,M=c>2?atoi(v[2]):1;for(int i=0;i<M;i++)b+=selftest(4+i)!=0;printf("RESULT self-test: %d of %d rounds with a failure %s\n",b,M,b?"FAILED":"OK");return b?1:0;}if(md=="control")return control();if(md=="random")return stress(c>2?atoi(v[2]):6000);
  if((md=="cover"||md=="one")&&c>4){int ch=atoi(v[2]);static const int NN[4][3]={{0,0,0},{26,40,2},{10,42,20},{24,8,20}};const int*M=NN[ch];double lo[3]={0,ch==2?-5.:0,0},hi[3]={ch==1?1-BETA1+1e-12:ch==2?BETA1:1.3,ch==1?2.:ch==2?GM:(rec(V(GM))).h,ch==1?MU0:1.};
    if(ch==3)hi[0]=2.04;vector<double> E[3];for(int d=0;d<3;d++)for(int i=0;i<=M[d];i++)E[d].push_back(i==0?lo[d]:i==M[d]?hi[d]:lo[d]+(hi[d]-lo[d])*i/M[d]);
    if(!(NMIN>=6&&(V(MU0)*V((double)NMIN)).lo()>=1-1e-15&&MU0>=rec(V((double)NMIN)).h&&(V(1)-V(BETA1)-V(hi[0])).h<=(ch==1?0:9)&&(ch!=3||(V(hi[1])*V(GM)).lo()>=1))){puts("RESULT parameter range wrong");return 1;}
    long closed=0,open=0,part=0,k=0;int T=M[0]*M[1]*M[2],i0=atoi(v[3]),m0=atoi(v[4]);for(int a=0;a<T;a++)if(md=="one"?a==i0:a%m0==i0){int p[3]={a/(M[1]*M[2]),a/M[2]%M[1],a%M[2]};HB q;for(int d=0;d<3;d++){q.x[2*d]=E[d][p[d]];q.x[2*d+1]=E[d][p[d]+1];}q.w=1;k++;if(!rootbox(ch,q,c>5?atol(v[5]):4000000000L,closed,open))if(part++<10)printf("  root %d [%.4g %.4g] [%.4g %.4g] [%.4g %.4g] not complete\n",a,q.x[0],q.x[1],q.x[2],q.x[3],q.x[4],q.x[5]);}
    bool ok=!open&&!part&&!gaps&&k>0;printf("RESULT all n >= %d, chart %d share %s of %s: roots %ld of %d closed %ld (no hole %ld, S %ld, W<=0 %ld) open %ld incomplete roots %ld gaps %ld cells %ld %s\n",NMIN,ch,v[3],v[4],k,T,closed,cnt[1],cnt[2],cnt[3],open,part,gaps,ncell,ok?"CLOSED":"NOT CLOSED");return ok?0:1;}
  return 2;}
