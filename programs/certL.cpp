// Interval certificate, one dimension D = n+2 at a time, for charged black holes with positive cosmological constant.
// It covers ALL holes with 1/(n-2) < beta < 1, K > 0 (beta = B/n, K = f'(1)/((n-1) beta (1-beta))) by boxes and shows for each box one of:
//  (a) no hole, or U has no zero between the horizons; (b) W <= 0 everywhere for one barrier: l = 2 grows and the hole is not critical;
//  (d) W >= 0 everywhere for one barrier: l = 2 does not grow and the hole is not critical;
//  (c) S_2 >= 0 and S_A >= 0 between the horizons, with t >= t_h everywhere and t >= t(barrier) as long as W <= 0 from the outer horizon inwards.
// Every tested cell is recorded. A box of holes counts only if the recorded cells cover the whole range from s = 0 to s = 1 without a gap,
// and a root box counts only if its closed parts add up to all of it. Formulas: README.md. Only + - * / and sqrt are used, every result is widened outwards.
// usage: certL n test | certL n control | certL n part i m (share i of m) ; exit code 1 if anything fails or stays open
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <string>
#include <map>
using namespace std;
static const double INF=1e300;
struct I{double l,h;I(double a=0):l(a),h(a){}I(double a,double b):l(a),h(b){}};
static inline double dn(double x){return x-fabs(x)*2.3e-16-1e-290;} static inline double up(double x){return x+fabs(x)*2.3e-16+1e-290;}
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline bool fin(double p,double q,double r,double s){return fabs(p)<1e302&&fabs(q)<1e302&&fabs(r)<1e302&&fabs(s)<1e302;} // false for inf and NaN
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;if(!fin(p,q,r,s))return I(-INF,INF);return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I inv(I b){if(b.l>0||b.h<0)return I(dn(1/b.h),up(1/b.l));return I(-INF,INF);}
static inline I operator/(I a,I b){if(b.l>0||b.h<0){double p=a.l/b.l,q=a.l/b.h,r=a.h/b.l,s=a.h/b.h;if(!fin(p,q,r,s))return I(-INF,INF);return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}return I(-INF,INF);}
static inline I sq(I a){double m=max(fabs(a.l),fabs(a.h)),k=(a.l<=0&&a.h>=0)?0:min(fabs(a.l),fabs(a.h));return I(max(0.0,dn(k*k)),up(m*m));}
static inline I isqrt(I a){return I(dn(sqrt(max(a.l,0.0))),up(sqrt(max(a.h,0.0))));}
static inline I hullmax(I a,I b){return I(max(a.l,b.l),max(a.h,b.h));}
static int n,N;static I zz;
static map<double,I> R2map;static I R2raw(double v){ // (1-v)^{-z} = 1+zv+v^2 R2 ; series with tail bound, 0<=v<=0.85
  I sum=0,c=1,p=1;int K=130;for(int k=1;k<=K;k++){c=c*(zz+I(k-1))/I(k);if(k>=2){sum=sum+c*p;p=p*I(v);}}I tail=c*p/(I(1)-I(v));return I(sum.l,(sum+tail).h);}
static I R2pt(double v){auto it=R2map.find(v);if(it!=R2map.end())return it->second;I r=R2raw(v);if(R2map.size()<2000000)R2map[v]=r;return r;}
static double Alo=0,Ahi=1;                // extra bounds for A = L/(e+L)
struct Sl{I a,s,f;};                       // value at e=0, slope, value: f = a + e s
static Sl mkS(I a,I s,I e){Sl r;r.a=a;r.s=s;r.f=a+e*s;return r;}
static Sl operator+(Sl x,Sl y){Sl r;r.a=x.a+y.a;r.s=x.s+y.s;r.f=x.f+y.f;return r;} static Sl operator-(Sl x,Sl y){Sl r;r.a=x.a-y.a;r.s=x.s-y.s;r.f=x.f-y.f;return r;}
static Sl operator*(Sl x,Sl y){Sl r;r.a=x.a*y.a;r.s=x.a*y.s+x.s*y.f;r.f=x.f*y.f;return r;} static Sl operator*(I c,Sl y){Sl r;r.a=c*y.a;r.s=c*y.s;r.f=c*y.f;return r;}
static inline I pos(I a){return I(max(a.l,0.0),max(a.h,0.0));} static inline I cap(I a,I b){return I(max(a.l,b.l),min(a.h,b.h));}
static I mu,rho,b,o1,o3,o4,m1m;            // 1/n,(1+mu)/(1-mu),b,1+mu,1+3mu,1+4mu-mu^2,1-mu
struct Q{bool flat=false;double w,gf;I z1;I e,K,be,nu,a0,G,Ga,l,la,q,k1,bx1,y0,den,c1,ch,c,z0,cp1,cp,x,ga,qh,io,i,th1,gp;Sl sc,sq_,sx,scp,snu;I P2,Q2,P3,Q3,P4,P5,br0;bool skip;};
static Q mk(I e,I K,double w,double gf=-1){Q o;o.skip=false;o.w=w;o.e=e;o.K=K;I one(1);o.be=one-e;o.nu=mu/o.be;o.a0=inv(one+I(2)*o.nu/o1);
  o.G=(I(2)*(one-o.nu)/m1m-K)/(o.a0+rho);o.Ga=o.G*o.a0;o.l=e+o.be*o.G;o.la=e*o.l;o.q=sq(o.be)+e*o.be*o.Ga;
  if(o.l.h<=0||o.q.h<=0){o.skip=true;return o;} o.l=pos(o.l);o.la=pos(o.la);o.q=pos(o.q);
  o.k1=e*o.be*K;o.bx1=-(I(2)*mu*o.Ga/o1);o.y0=one-b*o.la;o.den=o1-o.la;
  o.c1=(o.l*(sq(m1m)*o.la/o1-(one-I(2)*mu))-I(2)*o.nu*o.y0*o.Ga/o1)/o.den;o.ch=one+e*o.c1;o.c=o.be*o.ch;
  o.z0=o.y0*(one+mu*(I(2)*o.Ga/o1-o.be*o.l)/o.den);o.gf=gf;o.cp1=gf<0?o.z0-I(w)*o.be*K:I(gf)*(o.z0-o.be*K);o.z1=e*((I(1)-I(gf))*o.z0+I(gf)*o.be*K);o.cp=e*o.cp1;o.x=I(2)*o.be+e*o.bx1;
  o.ga=o.Ga/o.be;o.qh=pos(one+e*o.ga);o.gp=pos(o.ga);o.io=o.gp/(one+isqrt(one+e*o.gp));o.i=e*o.io;o.th1=o1/(one+o.nu);
  o.sc=mkS(one,o.be*o.c1-one,e);o.sq_=mkS(one,o.be*o.Ga-(one+o.be),e);o.sq_.f=o.q;o.sx=mkS(I(2),o.bx1-I(2),e);o.scp=mkS(I(0),o.cp1,e);o.snu=mkS(mu,o.nu,e);
  Sl sb=mkS(one,I(-1),e);
  Sl p2=o1*(o.sc*o.sc)-m1m*(o.sc*o.sx)-(I(4)*mu)*(sb*o.sc)+I(2)*(sb*o.sx)-(I(3)-mu)*o.sq_-(I(3)+mu)*o.scp;o.P2=p2.s;
  o.Q2=I(2)*o.be*o.c*(I(3)-I(2)*mu)-b*(I(2)*o.be*o.x-(I(3)-mu)*o.q)+o.cp*(I(3)-mu);
  Sl p3=o.snu*((I(2)*o1)*(o.sc*o.scp)+(I(2)*m1m)*(o.sq_*o.sc))+m1m*(o.sc*o.sx)-(o1*(one-I(2)*mu))*(o.sc*o.sc)-o1*o.sq_-(one-mu+I(4)*sq(mu))*o.scp;o.P3=p3.s;
  o.Q3=m1m*o.q+o.cp*(one+I(5)*mu-I(4)*sq(mu));
  o.P4=o.cp1*(o.nu*(o1*o.cp+m1m*o.q)+I(2)*m1m*o.x-I(2)*o1*(one-I(2)*mu)*o.c);o.P5=-(o.cp1*(o1*(one-I(2)*mu)*o.cp+m1m*o.q));
  o.br0=b*(one-o.la+mu*(one+o.la)+e*o.bx1/o.be)+m1m*o.y0-o.ch;return o;}
struct R{double Al=0;bool out,Sh,Sz,Wm,Wp;I s2h,sah,s2z,saz,W;};   // out: f<0 (beyond r_c); Sh,Sz: (S) for t_h, for the barrier; Wm: W<=0 and ze>0
static bool second(const Q&o,I m0,I A1,I t,I p,I ns){ // needed only if the coefficient of p^2/f can be positive
  I C=I(2)*o1*m0-o3*(I(1)+o.i);if(C.h<=0)return true;I a2=A1+I(2)*mu*m1m*t;I S=t*A1+mu*m1m*sq(t)+p*a2/(I(2)*o.be*ns)-(I(2)*o1*m0-o3);return S.l>=0;}
static double AEM=0,REQ=0;  // REQ: control only, asks for S_2 >= REQ la
// near the hole: s = 1-v, v in [va,vb], and al = k1/(k1+v) in [aa,ab] (aa<0: computed)
static R nearc(const Q&o,double va,double vb,double aa,double ab,int kd=1){R r;I one(1),v(va,vb),s=one-v,e=o.e,w(o.w);I R2(R2pt(va).l,R2pt(vb).h);
  I al,ae;I bK=o.be*o.K; // ae = al/e = beta K/(k1+v)
  if(aa<0){al=I(o.k1.l<=0?0:dn(dn(o.k1.l)/up(o.k1.l+vb)),up(up(o.k1.h)/dn(o.k1.h+va)));al.h=min(al.h,1.0);double kl=max(0.0,bK.l),kh=bK.h;ae=I(dn(kl/up(up(e.h*kl)+vb)),up(kh/dn(dn(e.l*kh)+va)));}
  else if(kd==2){ae=I(aa,ab);I u=e*ae;al=I(max(0.0,u.l),ab>=INF?1.0:min(1.0,u.h));if(al.l>1){r.out=true;return r;}} // cells in al/e
  else{al=I(aa,ab);double kl=max(0.0,bK.l);ae=I(max(e.h>0?dn(aa/e.h):0,max(AEM,dn(kl/up(up(e.h*bK.h)+vb)))),INF);if(e.l>0)ae.h=up(ab/e.l);if(ae.h<ae.l){r.out=true;return r;}} // cells in al, al/e >= AEM
  I ab1=I(max(0.0,dn(1-al.h)),min(1.0,up(1-al.l)));I rv=zz+v*R2,F2=o.q-o.la*R2,Dn=al+ab1*F2;r.out=Dn.h<0;if(r.out)return r;Dn=pos(Dn);
  I ns=o.nu+s,m1=one-o.nu/ns,m0=o.nu/ns,A1=o4*m1+I(4)*mu*m0,co=I(2)*o1*m0-o3,Th=inv(o.be*(one+o.nu));
  I X=(o.th1+o.be)/(one+o.nu)-o.be*o.Ga+o.l*R2,eh=(ab1*X-ae)/Dn,Eh=sq(o.th1)*ab1/Dn;
  r.s2h=Th*A1+mu*m1m*e*sq(Th)+eh*co-o3*o.io*Eh;I u1=ae-ab1*o.l*R2,u2=ae+ab1*(o.be*o.Ga-o.l*R2);r.sah=I(min(u1.l,u2.l),min(u1.h,u2.h));
  r.Sh=r.s2h.l>=REQ*o.l.l&&r.sah.l>=0&&second(o,m0,A1,e*Th,o.th1*v,ns);
  // barrier
  I z2s=o.sc.s+o.cp1*(I(2)-v)-b*o.l*rv,ze2=cap(one+e*z2s,o.c+o.cp*(I(2)-v)-b*o.la*rv),F2s=o.sq_.s-o.l*R2;I Zn=w*al+ab1*ze2;
  if(Zn.l<=0){r.Sz=r.Wm=r.Wp=false;return r;}
  I vp=ab1/Zn,Phi=sq(o.be)*o.c1-o.be*o.Ga+o.be*o.cp1*(I(2)-v)-o.be*b*o.l*rv+o.l*R2,P1=one+vp*((w*o.be-one)*bK+v*Phi);
  I T=P1/(o.be*ns),Psi=F2s-I(2)*z2s-e*sq(z2s),E=ab1*Dn/sq(Zn),ep=(ab1*ae*(one-I(2)*w*ze2)-sq(w)*al*ae+sq(ab1)*Psi)/sq(Zn);
  r.s2z=T*A1+mu*m1m*e*sq(T)+ep*co-o3*o.io*E;r.saz=I(2)*T+e*sq(T)-ep-sq(one+e*T)*o.gp/(one+e*o.gp);
  r.Sz=(one+e*T).l>0&&r.s2z.l>=REQ*o.l.l&&r.saz.l>=0&&second(o,m0,A1,e*T,v*Dn/Zn,ns); // 1+t > 0, that is p < (n+1)/n
  // sign of W: (al^2 A + al ab1 B + ab1^2 C)/e
  Sl sv=mkS(one,o.nu*I(0),e);(void)sv;Sl S_=mkS(s,I(0),e),Z2=mkS(one,z2s,e),F_=mkS(one,F2s,e);Z2.f=ze2;F_.f=F2;
  Sl J=mkS(I(2)*m1m*s,m1m*((I(4)-I(2)*v)*o.sq_.s-o.sx.s)-I(2)*mu*o.l*rv,e);
  Sl Hz=mkS(m1m*s+I(2)*mu,m1m*s*(o.sc.s+I(2)*o.cp1*s)-I(2)*mu*b*o.l*(one+v*rv),e);
  Sl k=o1*(o.snu-(one-I(2)*mu)*S_),kk=m1m*(S_-o.snu),nps=o.snu+S_;
  Sl C=k*(Z2*Z2)+v*(kk*(F_*Z2))+nps*(Z2*J-F_*Hz);
  I A=k.f*sq(w)+ns*w*m1m+v*w*kk.f,B=I(2)*w*ze2*k.f+v*kk.f*(ze2+w*F2)+ns*(w*J.f+m1m*ze2-Hz.f);
  r.W=ae*(al*A+ab1*B)+sq(ab1)*C.s;r.Wm=r.W.h<=0;r.Wp=r.W.l>=0;return r;}
// far: t = r_h/r in [ta,tb], s = t^N, L in [L1,L2] in addition
static R farc(const Q&o,double ta,double tb,double L1,double L2){R r;if(ta==0){if(L1>0)tb=min(tb,up(sqrt(up(up(o.la.h)/L1))));if(L2<1)ta=max(0.0,dn(sqrt(dn(dn(o.la.l)/L2))));if(ta>=tb){r.out=ta>tb;if(r.out)return r;}}
  I one(1),e=o.e,t(ta,tb);I p1=1,p2=1;for(int i=0;i<N;i++){p1=p1*I(ta);p2=p2*I(tb);}I s(ta==0?0:max(0.0,p1.l),p2.h);I t2=sq(t);
  I L(max(L1,max(0.0,dn(o.la.l/up(tb*tb)))),ta>0?min(L2,up(o.la.h/dn(ta*ta))):L2);r.out=L.l>L.h||L.l>1;if(r.out)return r;L.h=min(L.h,1.0);
  I A,H;{double al=0,ah=1; // A = L/(e+L), two ways
    double g1=max(0.0,dn(o.l.l/up(tb*tb)));al=dn(g1/up(1+g1));if(L.l>0)al=max(al,dn(L.l/up(L.l+e.h)));if(ta>0){double g2=up(o.l.h/dn(ta*ta));ah=min(1.0,up(g2/dn(1+g2)));}if(e.l>0)ah=min(ah,up(L.h/dn(L.h+e.l)));A=I(max(0.0,al),ah);al=max(al,Alo);ah=min(ah,Ahi);if(al>ah){r.out=true;return r;}A=I(max(0.0,al),ah);H=I(max(0.0,dn(1-ah)),min(1.0,up(1-al)));r.Al=A.l;}
  I f=one-L-o.x*s+o.q*sq(s);r.out=f.h<0;if(r.out)return r;f=pos(f);I v=one-s,h=e+o.be*v,ns=o.nu+s,m1=s/ns,m0=o.nu/ns;m1=cap(m1,one-m0);I A1=o4*m1+I(4)*mu*m0,co=I(2)*o1*m0-o3,Wt=e+L,Th=inv(o.be*(one+o.nu));
  I M=A+H*(o.bx1*s-o.be*o.Ga*sq(s));I eh=(M-H*(ns/(one+o.nu))*(h+o.th1*v))/f,Eh=sq(o.th1*v)/f;
  r.s2h=H*Th*A1+mu*m1m*H*e*sq(Th)+eh*co-o3*o.io*H*Eh;I u=v*o.be*o.K*H-A+H*o.l*(one+zz*v),u2=u+sq(v)*H*o.be*o.Ga;r.sah=I(min(u.l,u2.l),min(u.h,u2.h));
  r.Sh=f.l>0&&r.s2h.l>=REQ*o.l.l&&r.sah.l>=0&&second(o,m0,A1,e*Th,o.th1*v,ns);
  I ze=one-b*L-s*(o.c+o.cp*s);if(ze.l<=0){r.Sz=r.Wm=r.Wp=false;return r;}
  if(o.flat){I g=f/ze,rf=m1m*s*(o.x-I(2)*o.q*s)-I(2)*mu*L,Hz=m1m*s*(o.c+I(2)*o.cp*s)+I(2)*mu*(one-b*L); // any c, c': W mu nu/ze^2
    r.W=o1*(o.nu-(one-I(2)*mu)*s)+m1m*(s-o.nu)*g+(o.nu+s)*((rf-g*Hz)/ze);r.Wm=r.W.h<=0;r.Wp=r.W.l>=0;r.Sz=false;return r;}
  I Nm=A*(I(2)*o.nu/o1+b*s)+H*s*(o.bx1/o.be-o.Ga*s-o.c1*h-o.cp1/o.be*s*h),Tw=(A*(I(2)*m0/o1+b*m1)+H*m1*(o.bx1/o.be-o.Ga*s-o.c1*h-o.cp1/o.be*s*h))/ze;
  I ep=(A*b+H*s*(o.be*o.c1+o.cp1*s)-o.be*Nm/ze)/ze,E=f/sq(ze),tt=Wt*Tw;
  r.s2z=Tw*A1+mu*m1m*Wt*sq(Tw)+ep*co-o3*o.io*H*E;r.saz=I(2)*Tw+Wt*sq(Tw)-ep-sq(one+tt)*H*o.gp/(one+e*o.gp);
  r.Sz=(one+tt).l>0&&r.s2z.l>=REQ*o.l.l&&r.saz.l>=0&&second(o,m0,A1,tt,f/ze,ns);
  I lr=cap(L-o.la,L*(one-t2)),br=o.br0-b*m1m*lr,Ar=cap(A-o.l*H,A*(one-t2));
  r.W=-(I(2)*mu*Ar*br)+s*(o.nu*(H*o.P2+A*o.Q2)+s*((H*o.P3+A*o.Q3)+s*H*(o.P4+s*o.P5)));r.Wm=r.W.h<=0;r.Wp=r.W.l>=0;return r;}
// near the hole, growth barrier (gf >= 0): only the sign of W, ze(1) = z1 > 0
static R nearg(const Q&o,double va,double vb){R r;I one(1),v(va,vb),s=one-v,R2(R2pt(va).l,R2pt(vb).h),rv=zz+v*R2,F2=o.q-o.la*R2,D=o.k1+v*F2;r.out=D.h<0;r.Sh=r.Sz=false;if(r.out)return r;D=pos(D);I f=v*D;
  I ze=o.z1+v*(o.c+o.cp*(I(2)-v)-b*o.la*rv);if(ze.l<=0){r.Wm=r.Wp=false;return r;}I J=m1m*(I(4)*o.q-o.x-I(2)*o.q*v)-I(2)*mu*o.la*rv,Hz=m1m*s*(o.c+I(2)*o.cp*s)-I(2)*mu*b*o.la*(one+v*rv)+I(2)*mu;
  I g=f/ze;r.W=o1*(o.nu-(one-I(2)*mu)*s)+m1m*(s-o.nu)*g+(o.nu+s)*((m1m*o.k1+v*J)/ze-g*Hz/ze);r.Wm=r.W.h<=0;r.Wp=r.W.l>=0;return r;}
// AF: W <= 0 may have failed at points with A <= AF only; along one solution A decreases as s grows, so W <= 0 so far at points with A >= AF
struct St{bool W;int G;double AF;bool strict;};  // W: barrier inequality holds so far; G = 1: only W <= 0 is asked for (l = 2 grows), G = 2: only W >= 0 (l = 2 does not grow and is not critical)           // running state from s=0 upwards
// record of the cells that were really tested and accepted
struct Leaf{double lo[3],hi[3];};static vector<Leaf> leaf;static long nocover=0;static int GAP=0;
static void note(int kind,double a,double c,double d,double g){Leaf q;if(kind==0){q={{a,d,Alo},{c,g,Ahi}};}else if(d<0){q={{a,0,0},{c,1,1}};}else{q={{d,a,0},{g,c,1}};}leaf.push_back(q);}
// is the box [lo,hi] contained in the union of the recorded cells? (cut at end points of cells until each piece lies in one cell)
static long deep=0;static bool covered(const double*lo,const double*hi,int dep=0){if(dep>deep)deep=dep;if(dep>20000)return false; /* every cut uses up an end point */ for(auto&q:leaf){bool in=true;for(int k=0;k<3;k++)in=in&&q.lo[k]<=lo[k]&&q.hi[k]>=hi[k];if(in)return true;}
  for(auto&q:leaf){bool meet=true;for(int k=0;k<3;k++)meet=meet&&q.lo[k]<hi[k]&&q.hi[k]>lo[k];if(!meet)continue;for(int k=0;k<3;k++)for(int j=0;j<2;j++){double x=j?q.hi[k]:q.lo[k];if(x>lo[k]&&x<hi[k]){double h2[3]={hi[0],hi[1],hi[2]},l2[3]={lo[0],lo[1],lo[2]};h2[k]=x;l2[k]=x;return covered(lo,h2,dep+1)&&covered(l2,hi,dep+1);}}}
  return false;}
static long cells=0;static int MD=8;
static bool DBG=false;
static bool one(const Q&o,int kind,double a,double c,double d,double g,St&S,int dep){ // returns false if the cell cannot be closed
  cells++;R r=kind==0?farc(o,a,c,d,g):o.gf>=0?nearg(o,a,c):nearc(o,a,c,d,g,kind);if(S.G&&!r.out&&(S.G==1?r.Wm:r.Wp)&&(S.G==1?r.W.h<0:r.W.l>0))S.strict=true;
  if(r.out||(S.G==1&&r.Wm)||(S.G==2&&r.Wp)){note(kind,a,c,d,g);return true;}
  if((S.G==1&&r.W.l>0)||(S.G==2&&r.W.h<0))return false; // wrong sign for certain: this rule cannot hold
  bool pc=Alo>0||Ahi<1,sw=S.W&&(kind==0?r.Al>=S.AF:S.AF==0);if(S.G)goto split;if((r.Sh&&(r.Wm||!S.W))||(sw&&r.Wm&&r.Sz)){note(kind,a,c,d,g);return true;}
  split:if(kind==0&&a==0&&d==0&&g<.02&&c>1e-3)return one(o,0,0,.5*c,d,g,S,dep)&&one(o,0,.5*c,c,d,g,S,dep);
  if(kind==0&&c<=.3&&(a==0?c<=1e-3:1)&&Alo==0&&Ahi==1&&!S.G){bool k=true;for(int i=31;i>=0&&k;i--){Alo=i/32.;Ahi=(i+1)/32.;k=one(o,0,a,c,d,g,S,99);}Alo=0;Ahi=1;return k;} // larger A = smaller s first
  if(dep<(o.be.h<.2?MD+3:MD)){ // subdivide, in increasing s
    if(kind==0){double m=.5*(a+c);if(a==0){if(g-d<1e-5)goto end;double k=.5*(d+g);return one(o,0,a,c,k,g,S,dep+1)&&one(o,0,a,c,d,k,S,dep+1);} /* larger L first */return one(o,0,a,m,d,g,S,dep+1)&&one(o,0,m,c,d,g,S,dep+1);}
    if(d>=0){if(kind==1&&g-d<1e-3)goto end;double m=g>=INF?max(2*d,1.0):.5*(d+g);return one(o,kind,a,c,d,m,S,dep+1)&&one(o,kind,a,c,m,g,S,dep+1);}
    if(d<0){double m=a>0?sqrt(a*c):.5*c;if(c-a>.1)m=.5*(a+c);return one(o,1,m,c,d,g,S,dep+1)&&one(o,1,a,m,d,g,S,dep+1);}}
  end:if(S.G)return false;if(!r.Wm){if(pc)S.AF=max(S.AF,Ahi);else S.W=false;}if(r.Sh){note(kind,a,c,d,g);return true;}
  if(DBG){printf("  fail A[%.3f %.3f] kind %d [%.6g %.6g] [%.6g %.6g] W-state %d Sh%d %.3g %.3g | Wm%d %.3g..%.3g | Sz%d %.3g %.3g\n",Alo,Ahi,kind,a,c,d,g,S.W,r.Sh,r.s2h.l,r.sah.l,r.Wm,r.W.l,r.W.h,r.Sz,r.s2z.l,r.saz.l);DBG=false;}return false;}
// one stage = one cell of the list below; it counts only if the recorded cells cover it and if it starts exactly where the last stage ended
struct Chain{double L=1,T=-1,V=-1,ae=-1,al=0;bool ok=true;};
static bool stage(const Q&o,St&S,Chain&C,int kind,double a,double c,double d,double g){leaf.clear();double a2=a,c2=c,d2=d,g2=g; // GAP: control, the tested cell is a little too small
  if(GAP==1&&kind==0&&a==0&&d<.35&&g>.35)g2=g-1e-9;if(GAP==2&&kind==0&&a>0)a2=a+1e-9;if(GAP==3&&kind==1&&d<0)c2=c-1e-9;if(GAP==4&&kind==2)d2=d+1e-9;if(GAP==5&&kind==1&&d>=0)g2=g-1e-9;
  if(!one(o,kind,a2,c2,d2,g2,S,0))return false;
  double l0[3]={a,0,0},h0[3]={c,1,1};if(kind==0){l0[1]=d;h0[1]=g;}else if(d>=0){l0[0]=d;h0[0]=g;l0[1]=a;h0[1]=c;}
  bool k=covered(l0,h0);if(!k&&getenv("SHOWGAP"))printf("  stage not covered: kind %d [%.17g %.17g] [%.17g %.17g], cells %zu\n",kind,a,c,d,g,leaf.size());
  if(kind==0&&a==0){k=k&&g==C.L;C.L=d;if(d==0)C.T=c;}
  else if(kind==0){k=k&&a==C.T&&d==0&&g==1;C.T=c;}
  else if(d<0){if(C.V<0){I p=1;for(int i=0;i<N;i++)p=p*I(C.T);k=k&&p.l>=up(1-c);}else k=k&&c==C.V;C.V=a;} // first near cell: s(T) >= 1-c
  else if(kind==2){k=k&&a==0&&c==C.V&&(C.ae<0||d==C.ae);C.ae=g;}
  else{k=k&&a==0&&c==C.V&&C.ae>=AEM&&d==C.al;C.al=g;}
  if(!k)C.ok=false;return true;}
// all cells for one box and one barrier, from s = 0 to s = 1; true if every cell is accepted and the cells cover everything
static double ts;static bool whole(const Q&o,double&bad,int gr=0){St S;S.W=true;S.G=gr;S.AF=0;S.strict=false;Chain C;const int F=22;double tp[F+1];tp[0]=ts*.55;for(int i=1;i<F;i++)tp[i]=tp[0]+(ts-tp[0])*i/F;tp[F]=ts;
  for(int i=10;i>0;i--)if(!stage(o,S,C,0,0,tp[0],(i-1)/10.,i/10.)){bad=1-i/10.;return false;}
  for(int i=0;i<F;i++)if(!stage(o,S,C,0,tp[i],tp[i+1],0,1)){bad=tp[i];return false;}
  double c=.42;double kl=max(0.0,dn(o.be.l*o.K.l)),kh=up(o.be.h*o.K.h),ng=o.gf>=0?1:0,vm=ng>0?0:kl>.7*kh?min(.02,.03*kl):min(.05,10*kh);
  while(c>vm){double a=c>.2?c-.05:c*.7;if(ng>0&&c<=.02)a=0;if(a<vm*1.2)a=vm;if(GAP==6&&a==vm&&vm>0)a=vm*1.00002;if(!stage(o,S,C,1,a,c,-1,0)){bad=2-c;return false;}c=a;if(GAP==6&&c<=vm*1.0001)break;}
  bool full;if(ng>0)full=C.V==0;
  else{double lo=max(0.0,dn(kl/up(up(o.k1.h)+vm))),hi=o.e.l>0?up(1/o.e.l):INF,M=max(8.0,2*lo);AEM=0; // al/e runs over [lo,hi] for 0 < v <= vm
   double x=lo;while(x<hi&&x<M){double y=min(hi,x<.5?x+.1:x*1.25);if(!stage(o,S,C,2,0,vm,x,y)){bad=3+min(x,100.)*.01;return false;}x=y;}
   full=x>=hi;if(!full){AEM=M;for(int i=0;i<16;i++)if(!stage(o,S,C,1,0,vm,i/16.,(i+1)/16.)){bad=5+i/16.;return false;}full=C.al==1&&C.ae>=M;}if(C.V!=vm)full=false;}
  if(C.L!=0||C.T!=ts||!full)C.ok=false;
  if(!C.ok){nocover++;bad=9;return false;}return !gr||S.strict;} // rules with one sign of W: W must not vanish identically
static bool noU(const Q&o){I sU=o.nu/(I(1)-I(2)*mu);if(sU.h>=1)sU.h=1;I t2;/* s=t^N: L=la s^(-2/N) >= la(1+zz v+...) */I v=pos(I(1)-sU);I L=o.la*(I(1)+v*(zz+v*(zz*(I(1)+zz)/I(2))));I f=I(1)-L-o.x*sU+o.q*sq(sU);(void)t2;return f.h<0;}
static Q mkflat(I e,I K,double z){Q o=mk(e,K,.5,0);o.flat=true;o.cp1=o.cp=I(0);o.c=o.y0-I(z);o.z1=I(z);return o;} // c' = 0, ze(1) = z
static void init(int nn){n=nn;N=n-1;zz=I(2)/I(N);mu=inv(I(n));rho=I(n+1)/I(N);b=I(N)/I(n+1);o1=I(1)+mu;o3=I(1)+I(3)*mu;o4=I(1)+I(4)*mu-sq(mu);m1m=I(1)-mu;ts=0;double lo=0,hi=1;for(int i=0;i<60;i++){double m=.5*(lo+hi);if(pow(m,N)<.6)lo=m;else hi=m;}ts=hi;}
struct Box{double a,b,c,d,w;};static double rnd(){return rand()/(RAND_MAX+1.0);}
static double Kmax(double e){double m=1./n,be=1-e,nu=m/be,a0=1/(1+2*nu/(1+m)),r=(1+m)/(1-m);double g=min(e/be,e>0?be/(e*a0):1e9);return 2*(1-nu)/(1-m)+g*(a0+r);}
// self-test: point boxes against direct evaluation of the definitions
static int selftest(){int bad=0;long tests=0;for(int it=0;it<4000;it++){double e=rnd()<.3?pow(10,-4*rnd()):rnd()*(1-1./(n-2));if(1-e<1./(n-2))continue;double K=Kmax(e)*rnd()*.98,w=.3+.6*rnd();Q o=mk(I(e),I(K),w);if(o.skip)continue;
   double be=1-e,m=1./n,th=2/((n+1)*be),la=.5*(o.la.l+o.la.h),de=(la-e*e)/(1+th),q=be*be+de,x=2*be-de*th,bb=N/(n+1.),y0=1-bb*la,c=y0*(n*x-N*be*(1+la))/(n+1-n*la),k1=1-q-la*(n+1)/N,cp=y0-c-w*k1;
   if(la<1e-9||q<=0)continue;bool nr=it%2;double s,v,a,d;if(nr){v=.8*rnd();s=1-v;}else{double t=ts*(.3+.7*rnd());s=pow(t,N);v=1-s;a=t;}double r=nr?expm1(-2./N*log1p(-v)):1/(a*a)-1,L=la*(1+r),f=1-L-x*s+q*s*s;if(f<1e-3*v||f<=0)continue;
   R R_=nr?nearc(o,v,v,-1,0):farc(o,a,a,0,1);if(R_.out){bad++;continue;}double wt=nr?1/e:1/(e+L);double sg=1+n*be*s,h=1-be*s,S1=pow(fmax(1,sqrt(q)/be),-1);d=0;(void)d;
   for(int k=0;k<2;k++){double ze=1-bb*L-c*s-cp*s*s;if(k&&ze<=1e-3)continue;double t=k?n*(h-f/ze)/sg:e/(be+m),p=h-sg*t/n,E=p*p/f,g=S1/sg;double S2=g*((n+1.)*(n+1)*(1-p)-N/sg*p*(n+1-n*p)+2*(n+1)*E)-(n+3)*E,SA=g*g*pow(n+1-n*p,2)-E;double s2=S2/(S1*n)*wt,sa=SA*wt; // nu n sg S2/(bh n^2)/(nu+s) = S2/(bh n)
     I x2=k?R_.s2z:R_.s2h;double tol=1e-9*wt*(1+E+t*t);tests++;if(!(x2.l-tol<=s2&&s2<=x2.h+tol&&x2.h-x2.l<1e-3*wt*(1+E+t*t))){if(bad++<5)printf("S2 k%d near%d %g in [%g,%g]\n",k,nr,s2,x2.l,x2.h);}
     if(k){tests++;if(!(R_.saz.l-tol<=sa&&sa<=R_.saz.h+tol)){if(bad++<5)printf("SA near%d %g in [%g,%g]\n",nr,sa,R_.saz.l,R_.saz.h);}
       double rf=-2*L+N*x*s-2*N*q*s*s,rz=-2*bb*L+N*c*s+2*N*cp*s*s,W=(n+1)*(1-(n-2)*be*s)*ze*ze+sg*(rf*ze-f*rz-N*f*ze-2*f)+2*N*n*be*s*f*ze;W*=m*m/be;W*=nr?1/(e*(k1+v)*(k1+v)):1/(s*(e+L));double tw=1e-10*(nr?1/(e*(k1+v)*(k1+v)):1/(s*(e+L)))*1;tests++;if(!(R_.W.l-tw<=W&&W<=R_.W.h+tw)){if(bad++<5)printf("W near%d %g in [%g,%g]\n",nr,W,R_.W.l,R_.W.h);}}
     if(!k){double z=.3;Q g=mkflat(I(e),I(K),z);R G=nr?nearg(g,v,v):farc(g,a,a,0,1);double cg=y0-z,zg=1-bb*L-cg*s;if(zg>1e-3&&!G.out){double rf=-2*L+N*x*s-2*N*q*s*s,rz=-2*bb*L+N*cg*s,W=((n+1)*(1-(n-2)*be*s)*zg*zg+sg*(rf*zg-f*rz-N*f*zg-2*f)+2*N*n*be*s*f*zg)*m*m/be/zg/zg;tests++;if(!(G.W.l-1e-8<=W&&W<=G.W.h+1e-8)){if(bad++<5)printf("flat W near%d %g in [%g,%g]\n",nr,W,G.W.l,G.W.h);}}}
     if(nr&&!k){Q g=mk(I(e),I(K),.5,.5);R G=nearg(g,v,v);double cg=.5*(g.cp.l+g.cp.h),zg=1-bb*L-c*s-cg*s*s;if(zg>1e-3&&!G.out){double rf=-2*L+N*x*s-2*N*q*s*s,rz=-2*bb*L+N*c*s+2*N*cg*s*s,W=((n+1)*(1-(n-2)*be*s)*zg*zg+sg*(rf*zg-f*rz-N*f*zg-2*f)+2*N*n*be*s*f*zg)*m*m/be/zg/zg;tests++;if(!(G.W.l-1e-8<=W&&W<=G.W.h+1e-8)){if(bad++<5)printf("grow W %g in [%g,%g]\n",W,G.W.l,G.W.h);}}}
     if(!k){double hs=f-v*v*fmax(q,be*be);tests++;if((R_.sah.l>1e-9&&hs<-1e-9)||(R_.sah.h<-1e-9&&hs>1e-9)){if(bad++<5)printf("SAh near%d\n",nr);}}}}
  printf("n %d self-test: %ld comparisons, %d failed\n",n,tests,bad);return bad;}
static long grown=0,stable=0,flat=0;
static double WS[]={.6,.5,.2,-.5,-1.,.8};
static int close1(I e,I K,double&bad){if(e.l>.25&&e.h-e.l<.03)for(double w:{1.5,1.,2.5,.8,.65,.5}){Q o=mk(e,K,w);if(o.skip||noU(o))return 1;double b2;if(whole(o,b2,2)){stable++;return 1;}} // W >= 0 everywhere
  if(e.l>.25&&e.h-e.l<.02)for(double z:{.1,.17,.06}){Q o=mkflat(e,K,z);double b2;if(whole(o,b2,1)||whole(o,b2,2)){flat++;return 1;}} // c' = 0 first in small boxes
  for(int i=0;i<6;i++){Q o=mk(e,K,WS[i]);if(o.skip)return 1;if(i==0&&noU(o))return 1;if(whole(o,bad))return 1;if(i==1&&(e.h-e.l)>.02)break;}
  if(e.l>.4)for(int i=0;i<3;i++){Q o=mk(e,K,.5,i==0?.5:i==1?.25:.75);if(o.cp1.l<=0)continue;double b2;if(whole(o,b2,1)){grown++;return 1;}}
  if(e.l>.25)for(double z:{.4,.1,.2,.7}){Q o=mkflat(e,K,z);double b2;if(whole(o,b2,1)||whole(o,b2,2)){flat++;return 1;}} // c' = 0, either sign
  return 0;}
// one root box of holes, halved until every part is closed; the closed parts must add up to the whole root box (exact binary fractions)
static bool rootbox(Box R0,double lim,long&leaves,long&open,long&left,bool drop){vector<Box> st;st.push_back(R0);double cnt=0,area=0;
  while(!st.empty()){if(cnt>=lim){left+=st.size();break;}Box B=st.back();st.pop_back();cnt++;double bad=0;if(close1(I(B.a,B.b),I(B.c,B.d),bad)){leaves++;if(drop)drop=false;else area+=B.w;continue;}
    double we=(B.b-B.a)/max(.02,1-B.b)*1.5,wk=(B.d-B.c)/2;if(max(we,wk)<1e-5){open++;if(open<=8)printf("  open e [%.9g %.9g] K [%.9g %.9g] at %.3f\n",B.a,B.b,B.c,B.d,bad);continue;}
    if(we>wk){double x=.5*(B.a+B.b);st.push_back({x,B.b,B.c,B.d,B.w/2});st.push_back({B.a,x,B.c,B.d,B.w/2});}else{double x=.5*(B.c+B.d);st.push_back({B.a,B.b,x,B.d,B.w/2});st.push_back({B.a,B.b,B.c,x,B.w/2});}}
  return area==1;}
int main(int c,char**v){if(c<3){puts("usage: certL n mode ...");return 2;}init(atoi(v[1]));string md=v[2];if(getenv("MD"))MD=atoi(getenv("MD"));
  if(md=="test")return selftest()?1:0;
  if(md=="control"){ // the same boxes with S_2 >= 0 (true) and with S_2 >= 3 la (false for some of these holes)
    int a=0,z=0,k=0;srand(5);for(int i=0;i<40;i++){double e=.02+.3*rnd(),K=.1+1.2*rnd(),bad;I E(e,e+1e-5),KK(K,K+1e-5);k++;REQ=0;a+=close1(E,KK,bad);REQ=3;z+=close1(E,KK,bad);}REQ=0;
    printf("n %d control: true statement closed %d of %d, false statement closed %d of %d\n",n,a,k,z,k);int res=a==k&&z<k/2?0:1;
    // artificial gaps between cells: every box whose cells contain the gap must be refused. 6 is a loop that ends short of vm
    for(int G=1;G<=6;G++){int cl=0,tr=0;long n0=nocover;srand(6);for(int i=0;i<30;i++){double e=G==5||i%3==0?0:.02+.3*rnd(),K=G==5?0:.1+1.2*rnd(),bad;I E(e,e+1e-5),KK(K,K+1e-5);Q o=mk(E,KK,.5);GAP=0;if(!whole(o,bad))continue;tr++;GAP=G;cl+=whole(o,bad);GAP=0;}
      printf("n %d control, gap %d: boxes %d, accepted %d, gaps reported %ld\n",n,G,tr,cl,nocover-n0);if(tr<5||cl>0||nocover==n0)res=1;}
    {long l=0,o1_=0,l2=0;Box R0={.3,.32,.5,.6,1};bool x=rootbox(R0,500,l,o1_,l2,false),y=rootbox(R0,500,l,o1_,l2,true);printf("n %d control, one hole box dropped: complete %d, with the drop %d\n",n,x,y);if(!x||y)res=1;}
    {int g1=0,g2=0,both=0,order=0;for(double e:{.5,.6,.7,.8,.9}){if(1-e<=1./(n-2))continue;bool seen=false;for(int i=1;i<60;i++){double K=Kmax(e)*i/60.*.999,b1;bool x=false,y=false;for(double f:{.5,.25,.75}){Q o=mk(I(e),I(K),.5,f);if(!o.skip&&o.cp1.l>0)x=x||whole(o,b1,1);}for(double w:{1.5,1.,2.5}){Q o=mk(I(e),I(K),w);if(!o.skip)y=y||whole(o,b1,2);}for(double z:{.4,.1,.2,.7}){Q o=mkflat(I(e),I(K),z);if(!o.skip){x=x||whole(o,b1,1);y=y||whole(o,b1,2);}}
        g1+=x;g2+=y;both+=x&&y;if(y)seen=true;if(x&&seen)order++;}}
      printf("n %d control, rules (b) and (d): holes with W <= 0 %d, with W >= 0 %d, with both %d, in the wrong order %d\n",n,g1,g2,both,order);if(both||order||g1+g2==0)res=1;}
    nocover=0;printf("RESULT control n %d %s\n",n,res?"FAILED":"OK");return res;}
  if(md=="part"||md=="est"||md=="one"){ // part i m: roots number i mod m;  est k: k random roots, with a limit on the boxes
    const int NE=60,NK=60;double em=1-1./(n-2)+1e-12,Ep[NE+1],Kp[NK+1];for(int i=0;i<=NE;i++){Ep[i]=i==NE?em:em*i/NE;Kp[i]=6.*i/NK;}
    if(!(Ep[0]==0&&(I(1)-I(Ep[NE])).h<(I(1)/I(n-2)).l&&Kp[0]==0&&Kp[NK]==6)){puts("RESULT parameter range wrong");return 1;}long badroot=0;vector<pair<int,int>> rt;if(md=="one")rt.push_back({atoi(v[3]),atoi(v[4])});else if(md=="part"){int i=atoi(v[3]),m=atoi(v[4]);for(int a=0;a<NE*NK;a++)if(a%m==i)rt.push_back({a/NK,a%NK});}else{srand(c>4?atoi(v[4]):1);for(int k=0;k<atoi(v[3]);k++)rt.push_back({rand()%NE,rand()%NK});}
    double lim=c>5?atof(v[5]):1e18;long leaves=0,open=0,left=0;for(auto&p:rt)if(!rootbox({Ep[p.first],Ep[p.first+1],Kp[p.second],Kp[p.second+1],1},lim,leaves,open,left,false))badroot++;
    printf("RESULT n %d %s roots %zu closed boxes %ld grown %ld stable %ld flat %ld open %ld left %ld cells %ld uncovered %ld incomplete roots %ld longest %ld %s\n",n,md.c_str(),rt.size(),leaves,grown,stable,flat,open,left,cells,nocover,badroot,deep,open+left+nocover+badroot==0?"CLOSED":"NOT CLOSED");return open+left+nocover+badroot?1:0;}
  return 2;}
