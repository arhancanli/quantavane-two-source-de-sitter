// Interval certificate, for one dimension D = n+2: every hole that is critical for l = 2 has no growing mode with 3 <= l <= D-4.
// Notation and formulas: see README.md and the comments below.  Only + - * / and sqrt are used, every result is widened outwards; r^2 = t^-2 with t = r_h/r, s = t^N.
// usage: certify n part maxboxes [index count]
// part: 0 self-test of the formulas, 1 corner near r_h=r_c, 2 main part, 3 stable curve delta = delta0(B), 4 end of part 1, 5 control
// index count: only the first boxes number index, index+count, ... (to share the work between machines)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
static const double INF=1e300;
struct I{double l,h;I(double a=0):l(a),h(a){}I(double a,double b):l(a),h(b){}};
static inline double dn(double x){return x-fabs(x)*2.3e-16-1e-305;} static inline double up(double x){return x+fabs(x)*2.3e-16+1e-305;}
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
static int n,N;static I dbgZ,dbgW,dbgS;static int dbg=0;static bool force=false;static I b0,zz;           // b0=N/(n+1), zz=2/N
static I R2pt(double v){ // (1-v)^{-z} = 1+zv+v^2 R2 ; series with tail bound, 0<=v<=0.85
  I sum=0,c=1,p=1;int K=130;for(int k=1;k<=K;k++){c=c*(zz+I(k-1))/I(k);if(k>=2){sum=sum+c*p;p=p*I(v);}}I tail=c*p/(I(1)-I(v));return I(sum.l,(sum+tail).h);}
static I dR2pt(double v){I sum=0,c=1,p=1;int K=130;for(int k=1;k<=K;k++){c=c*(zz+I(k-1))/I(k);if(k>=3){sum=sum+c*I(k-2)*p;p=p*I(v);}}I om=I(1)-I(v);I tail=c*p*(I(K-2)/om+inv(sq(om)));return I(sum.l,(sum+tail).h);}
struct EP{double a;I b;};static I EPS; // a + eps b, a an exact integer
static EP ep(double a,I b=I(0)){EP r;r.a=a;r.b=b;return r;}
static EP operator+(EP x,EP y){return ep(x.a+y.a,x.b+y.b);} static EP operator-(EP x,EP y){return ep(x.a-y.a,x.b-y.b);}
static EP operator*(EP x,EP y){return ep(x.a*y.a,I(x.a)*y.b+x.b*I(y.a)+EPS*x.b*y.b);}
struct Box{I e,d,r;bool corner;}; // e=eps=n-B, d=delta'; corner: e,d unused: r=(B-B1)/kappa1, d=kappa1
struct Par{double t,zm,bf;};      // zeta1: 1/tau = 1/(t tau_h)+kappa1/zm ; bf = b/b0
struct Q{double t;I r;bool corner;I B,la,lat,q,qt,xt,x,kt,k1,itau,z1t,z1,ct,c,b,h,mu,be,bet,e;bool ok;bool skip;I dl;};
static Q mk(const Box&bx,const Par&P){Q o;o.t=P.t;o.r=bx.r;o.corner=bx.corner;o.ok=true;o.skip=false;I nn(n);I B1=I(n)/I(n-2);
  if(bx.corner){o.B=B1+bx.d*bx.r;o.e=nn-o.B;}else{o.e=bx.e;o.B=nn-bx.e;}
  I B=o.B;EPS=o.e;I ell=I(N)*(I(n+2)*B+nn)/(I((n+1)*n*n)*(I(1)+B));I ib=I(n+1)*B/(I(n+1)*B+I(2*n)),fac=ib+I(n+1)/I(N);
  I dl=bx.corner?bx.d/(o.e*ell*fac):bx.d;o.dl=dl;
  o.lat=ell*(I(1)-dl);o.qt=ell*(I(n+1)/I(N)+dl*ib);o.la=o.e*o.lat;o.q=I(1)-o.e*o.qt;if(o.q.h<=0||o.la.h<=0){o.skip=true;return o;}
  if(o.la.l<0)o.la.l=0;if(o.lat.l<0)o.lat.l=0;if(o.q.l<0)o.q.l=0;
  o.xt=o.qt+o.lat;o.x=I(1)+o.q-o.la;o.kt=bx.corner?bx.d/o.e:ell*fac*dl;o.k1=bx.corner?bx.d:o.e*o.kt;
  I ih=I(n+1)*I(n-2)/I(n)/(I(N)*(I(1)+B)); // 1/tau_h = ih (B-B1)
  if(bx.corner){I iz=ih*bx.r/I(P.t)+inv(I(P.zm));o.z1=inv(iz);o.z1t=o.z1/o.e;o.itau=o.k1*iz;}
  else{o.itau=ih*(B-B1)/I(P.t)+(P.zm<1e200?o.k1/I(P.zm):I(0));if(o.itau.l<=0){o.ok=false;return o;}o.z1t=o.kt/o.itau;o.z1=o.e*o.z1t;}
  o.b=b0*I(P.bf);o.h=I(N)*(I(1)-I(P.bf));o.ct=o.b*o.lat+o.z1t;o.c=I(1)-o.e*o.ct;
  o.mu=isqrt(o.q);I r=(inv(nn)-o.qt/(I(1)+o.mu));o.bet=(o.mu.l>0)?hullmax(I(0),r/o.mu):I(0,max(0.0,r.h>0?INF:0.0));
  I bb=o.mu.l>0?B/(nn*o.mu):I(dn(B.l/(n*o.mu.h)),INF);o.be=I(min(1.0,bb.l),min(1.0,bb.h));
  if(o.bet.h>=INF)o.bet=(I(1)-o.be)/o.e;
  return o;}
// one cell. near=true: v in [a,b]; near=false: t in [a,b]. returns bits: 1 Z>0, 2 Z<0, 4 every zero of Z is an upward crossing, 8 S>=0 , 16 empty (f<0)
static int cell1(const Q&o,bool near,double a,double bb,bool stab,double L1,double L2,double*Lw){
  I nn(n),v,s,Lam,sc,lR2h,R2;I t;
  if(near){v=I(a,bb);s=I(1)-v;sc=I(1);R2=I(R2pt(a).l,R2pt(bb).h);lR2h=o.lat*R2;}
  else{t=I(a,bb);I p1=1,p2=1;for(int i=0;i<N;i++){p1=p1*I(a);p2=p2*I(bb);}s=I(max(0.0,p1.l),p2.h);if(a==0)s.l=0;v=I(1)-s;sc=sq(t)/o.lat;if(a==0)sc.l=0;
    I lo=o.la/sq(I(bb)),hi=a>0?o.la/sq(I(a)):I(1);Lam=I(max(0.0,lo.l),min(hi.h,1.0));if(lo.l>1)return 16;if(Lw){Lw[0]=Lam.l;Lw[1]=Lam.h;return 0;}Lam=I(max(Lam.l,L1),min(Lam.h,L2));if(Lam.h<Lam.l)return 16;lR2h=(I(1)-sq(t)*(I(1)+zz*v))/sq(v);}
  // hats: tilde quantities times sc
  I qh=o.qt*sc,kh=o.kt*sc,z1h=o.z1t*sc,ch=o.ct*sc,lh=o.lat*sc;
  I lR2=near?o.la*R2:(Lam-o.la*(I(1)+zz*v))/sq(v);
  I F2=o.q-lR2;I zeta,ze2,voz,Fv; // f=v(k1+v F2)
  I vz_l=near?lh*(zz+R2*v):(lh*zz+lR2h*v); // lat*(z+R2 v)*sc
  I gh=ch+o.b*vz_l;ze2=o.c-o.b*(near?o.la*(zz+R2*v):(o.la*zz+lR2*v));
  I f=v*(o.k1+v*F2);if(!near){I f2=I(1)-Lam-o.x*s+o.q*sq(s);f=I(max(f.l,f2.l),min(f.h,f2.h));}
  if(f.h<0)return 16;
  zeta=near?o.z1+v*ze2:I(1)-o.b*Lam-o.c*s;
  {I alt=o.z1+v*ze2;zeta=I(max(zeta.l,alt.l),min(zeta.h,alt.h));}
  if(near){I m=ze2+(a>0?I((o.z1/I(bb)).l,(o.z1/I(a)).h):I((o.z1/I(bb)).l,INF));if(m.l<=0){if(zeta.l<=0)return 0;voz=v/zeta;}else voz=I(m.h>=INF?0.0:dn(1/m.h),up(1/m.l));}
  else{if(zeta.l<=0)return 0;voz=v/zeta;}
  I koz;{I w=ze2*v;if(zeta.l>0&&o.k1.l>=0)koz=o.k1/zeta;else koz=I(0,1e9);I alt=I(0,up(o.itau.h));if(ze2.l>=0&&koz.h>alt.h)koz.h=alt.h;(void)w;}
  I phi2h=qh+lR2h;I eg=I(1)-ze2;
  I Bs=I(1)+o.B*s,j=inv(Bs);I K1=I(2*N*(n+1))/nn*o.B;
  int out=15;I voz0=voz,koz0=koz;int M=1;bool useW=false;
  // near s=1 the ratio w = v/zeta is used as an independent variable: kappa1/zeta = (1-zeta2 w)/tau exactly
  if(near&&ze2.l>0){useW=true;voz0.h=min(voz0.h,up(1/ze2.l));M=(int)ceil((voz0.h-voz0.l)/0.03);if(M<1)M=1;if(M>40)M=40;}
  for(int pc=0;pc<M;pc++){
  if(useW){voz=I(voz0.l+(voz0.h-voz0.l)*pc/M*(1-1e-15),pc==M-1?voz0.h:voz0.l+(voz0.h-voz0.l)*(pc+1)/M*(1+1e-15));koz=o.itau*(I(1)-ze2*voz);koz=I(max(koz.l,0.0),min(koz.h,koz0.h));if(koz.h<koz.l)continue;}
  I r0h=voz*(phi2h-gh);
  // rho = f/(v zeta)
  I rho=koz+voz*F2;I er0=I(1)-I(1)*(I(1)-voz*(F2-ze2)*I(-1)); er0=voz*(ze2-F2); // eps*r0
  I E=I(3*n-1)*o.q;I onn=I(1)+nn*s;
  int res=0;
  I Zp;
  if(near){
    I Vh=I(2*N*(n+1))/nn*ze2+I(2*N*(n+1))*gh+I(2*N)*(o.B*kh-nn*v*phi2h-v*F2)-s*(E-I(n+1)*o.c*(I(1)-er0))-onn*(I(3*n-1)*qh-I(n+1)*(ch+o.c*r0h));
    I extra=0;if(stab){I R1; // s^{-1-z}-1 = v R1, R1 >= 1+z
      double lb=(I(1)+zz).l;if(a>0){I va(a);I e1=((I(1)+zz*va+sq(va)*R2pt(a))/(I(1)-va)-I(1))/va;lb=max(lb,e1.l);} // R1 increases with v
      extra=Bs*o.h*lh*I(lb,INF);}
    I kk=I(N)*Bs*kh+z1h*(I(n+1)*Bs-K1)+I(n+1)*o.c*Bs*(z1h-kh)*voz;
    // kk = kappa~ * A ; A from the ratio zeta1/kappa1 = tau
    I Vt=stab?I((Vh+extra).l,INF):Vh;
    Zp=kk+v*Vt;dbgZ=stab?kk+v*(Vh+Bs*o.h*lh*((inv(s*sq(I(1)))*(I(1)+zz*v+sq(v)*R2)-I(1))/v)):Zp; if(!stab){ if(Zp.l>0||(kk.l>=0&&Vt.l>0))res|=1; if(Zp.h<0||(kk.h<=0&&Vt.h<0))res|=2;
      if(o.itau.l>0||o.k1.l>0){I tau=inv(o.itau);I A=I(N)*Bs+tau*(I(n+1)*Bs-K1)+I(n+1)*o.c*Bs*(tau-I(1))*voz;if(A.l>=0&&Vt.l>0)res|=1;if(A.h<=0&&Vt.h<0)res|=2;}}
    else {if(Zp.l>0)res|=1;I tau=inv(o.itau);I A=I(N)*Bs+tau*(I(n+1)*Bs-K1)+I(n+1)*o.c*Bs*(tau-I(1))*voz;if(A.l>=0&&Vt.l>0)res|=1;out&=res;if(!out)break;continue;}
    if(!(res&3)&&zeta.l>0&&o.e.l>0.2){ // Z/zeta without division by eps, for boxes far from eps = 0
      I Zr=I(2*N)*o.B*f-K1*zeta+Bs*(I(n+1)*o.z1+I(N)*o.k1+E*v)-I(n+1)*o.c*Bs*v*rho;if(Zr.l>0)res|=1;if(Zr.h<0)res|=2;
      if(!(res&3)){I s2=sq(s),L0=I(1)-f-o.x*s+o.q*s2,D=I(2*n)*o.x-I(n+1)*o.c,K2=I(2*N)*o.B,b=o.b; // polynomial form and its derivative
        I a2=K2*b-K1*sq(b),a1=I(2)*b*K1-(I(1)+b)*K2-b*D+I(n+1)*o.c,a3=K2*(o.c+b*o.x)-I(2)*b*o.c*K1-b*(o.B*D-E)+I(n+1)*o.c*o.B,a5=b*o.B*E-K2*b*o.q;
        I a0=K2-K1+D-I(n+1)*o.c,a4=I(2)*o.c*K1-K2*(o.x+o.c)+o.B*D-E-o.c*D-I(n+1)*o.c*(o.B-o.x),a6=K2*(o.q+o.x*o.c)-K1*sq(o.c)-o.B*E-o.c*(o.B*D-E)-I(n+1)*o.c*(o.q-o.B*o.x);
        I Lp=o.la*(I(1)+zz*v+sq(v)*R2);Lp=I(max(Lp.l,L0.l),min(Lp.h,L0.h));
        double th[5]={0,1,2,-1,.5};for(int i=0;i<5;i++){I T=I(th[i])*zz;I dZ=((T-I(2)*zz)*a2*Lp+(T-zz)*a1+(T+I(1)-zz)*a3*s+(T+I(2)-zz)*a5*s2)*Lp+T*a0+(T+I(1))*a4*s+(T+I(2))*a6*s2;if(dZ.l>0){res|=4;break;}}}
    }
    if(!(res&7)&&o.corner&&zeta.l>0){ // Zn = kappa1 Ac + v Vc ; z1 stays of order one when kappa1 -> 0
      I u=I(n+1)*I(n-2)/nn*o.r*o.z1,Ac=I(N)*Bs-u,A0=I(N)*(I(1)+o.B)-u,Vc=I(n+1)*(o.c*Bs*(o.z1-o.k1)/zeta-o.B*o.z1)+o.e*Vh;
      I dR=I(dR2pt(a).l,dR2pt(bb).h),Q1=R2+v*dR,dF=-(o.la*dR),dz=-(o.b*o.la*Q1);
      I rp=(F2*o.z1-ze2*o.k1+v*(o.z1*dF-o.k1*dz)+sq(v)*(dF*ze2-F2*dz))/sq(zeta);
      I Vp=K1*o.b*o.la*Q1+I(2*N)*o.B*(F2+v*dF)-o.B*(E-I(n+1)*o.c*rho)-I(n+1)*o.c*Bs*rp,Zc=o.k1*Ac+v*Vc;
      if(Zc.l>0||(Ac.l>=0&&Vc.l>0))res|=1;if(Zc.h<0||(Ac.h<=0&&Vc.h<0))res|=2;
      if(A0.l>0){if(Vp.h<0)res|=4;else if((sq(v)*Vp).h<(o.k1*A0).l)res|=4;else{double cc=INF;if(Vc.h<0)cc=(I(max(Ac.h,0.0))/I(-Vc.h)*I(1.01)).h;if(F2.h<0)cc=min(cc,up(1/dn(-F2.h)));/* f>=0 gives v<=kappa1/(-F2) */if(cc<1e200&&(I(cc)*v*Vp).h<A0.l)res|=4;}}
    }
    if(force||!(res&7)){ // derivative of Zn/v
      I dR=I(dR2pt(a).l,dR2pt(bb).h),Q1=R2+v*dR;I tau=inv(o.itau);
      I a0=(I(1)+o.B)*I(N)+tau*(I(n+1)*(I(1)+o.B)-K1); {I lb=(I(1)+o.B)*I(N)*(I(1)-I(o.t));a0.l=max(a0.l,lb.l);} // a0 = (1+B)N(1-tau/tau_h) and tau <= t tau_h
      I br=F2*tau-ze2+v*(o.b*o.la*Q1-tau*o.la*dR);
      if(o.c.l>=0&&br.l>=0&&o.itau.h<=1&&a0.l>=0){
        I W=K1*o.b*o.lat*Q1-I(2*N)*(F2-o.la*dR*v)-I(2*N*n)*(phi2h+o.lat*dR*v)+I(2*N)+o.B*(I(3*n-1)*qh-I(n+1)*(ch+o.c*r0h))-I(n+1)*o.c*Bs*sq(voz)*(F2*o.b*o.lat*Q1-o.lat*dR*ze2);
        I A=I(N)*Bs+tau*(I(n+1)*Bs-K1)+I(n+1)*o.c*Bs*(tau-I(1))*voz; // Zn/eps = kappa~ A + v V
        I a0w=a0+I(n+1)*o.c*Bs*br*sq(voz);                           // v^2 (Zn/(eps v))' <= v^2 W - kappa~ a0w
        dbgW=W-o.kt*a0w/sq(v);dbg|=1;
        if(Vh.h<0){I C=I(max(A.h,0.0))/I(-Vh.h)*I(1.01);if((C*v*I(max(W.h,0.0))).h<a0w.l)res|=4;} // v>=C kappa~: Z<0 ; v<=C kappa~: derivative
        if(!(res&4)&&o.kt.l>0&&v.h>0&&(sq(v)*I(max(W.h,0.0))).h<(o.kt*a0w).l)res|=4;
        if(!(res&4)&&F2.h<0&&(I(up(1/dn(-F2.h)))*o.e*v*I(max(W.h,0.0))).h<a0w.l)res|=4; // f>=0 gives v<=kappa1/(-F2)
        double m=W.h;if(bb>0){I kd=o.kt*a0/sq(I(bb));m=up(W.h-kd.l);} if(m<0)res|=4;
        if(!(res&4)&&o.k1.l>=0){ // multiply by v^2/kappa1-free form: W'<0 iff v^2 W < kappa~ a0
          I lhs=sq(v)*I(max(W.h,0.0));if(lhs.h<(o.kt*a0).l)res|=4;}
      }
      if(!(res&4)&&useW&&o.c.l>=0&&br.l>=0&&o.itau.h<=1&&koz.l>0&&a0.l>=0){ // v^2 W < kappa~ a0 with v/kappa1 = w/koz
        I W=K1*o.b*o.lat*Q1-I(2*N)*(F2-o.la*dR*v)-I(2*N*n)*(phi2h+o.lat*dR*v)+I(2*N)+o.B*(I(3*n-1)*qh-I(n+1)*(ch+o.c*r0h))-I(n+1)*o.c*Bs*sq(voz)*(F2*o.b*o.lat*Q1-o.lat*dR*ze2);
        I lhs=v*(voz/koz)*o.e*I(max(W.h,0.0));if(lhs.h<a0.l)res|=4;}
      if(!(res&4)&&zeta.l>0){ // full intervals, eps not small
        I dF=-(o.la*dR),dz=-(o.b*o.la*Q1);I rp=(o.k1*(F2*tau-ze2+v*(tau*dF-dz))+sq(v)*(dF*ze2-F2*dz))/sq(zeta);
        if(tau.h>=INF)rp=(F2*(o.z1+v*I(0))-ze2*o.k1+v*(o.z1*dF-o.k1*dz)+sq(v)*(dF*ze2-F2*dz))/sq(zeta);
        I Vp=K1*o.b*o.la*Q1+I(2*N)*o.B*(F2+v*dF)-o.B*(E-I(n+1)*o.c*rho)-I(n+1)*o.c*Bs*rp;
        I lhs=sq(v)*Vp;I rhs=o.k1*a0; if((Vp.h<0&&a0.l>=0)||lhs.h<rhs.l)res|=4;}
    }
  }else{
    // Z = Lam(a2 Lam+a1+a3 s+a5 s^2)+eps(A0+A4 s+A6 s^2); divided by Lam ; sc = eps/Lam
    EP B=ep(n,I(-1)),q=ep(1,-o.qt),x=ep(2,-o.xt),c=ep(1,-o.ct),k1=ep(2.0*N*(n+1),-I(2*N*(n+1))/nn),k2=ep(2.0*N)*B,E_=ep(3*n-1)*q,np=ep(n+1),D0=ep(2*n)*x-np*c;
    EP A0=k2-k1+D0-np*c,A4=ep(2)*c*k1-k2*(x+c)+B*D0-E_-c*D0-np*c*(B-x),A6=k2*(q+x*c)-k1*c*c-B*E_-c*(B*D0-E_)-np*c*(q-B*x);
    if(A0.a!=0||A4.a!=0||A6.a!=0){printf("internal error %g %g %g\n",A0.a,A4.a,A6.a);exit(2);}
    I K2=I(2*N)*o.B,D=I(2*n)*o.x-I(n+1)*o.c,b=o.b;
    I a2=K2*b-K1*sq(b),a1=I(2)*b*K1-(I(1)+b)*K2-b*D+I(n+1)*o.c,a3=K2*(o.c+b*o.x)-I(2)*b*o.c*K1-b*(o.B*D-E)+I(n+1)*o.c*o.B,a5=b*o.B*E-K2*b*o.q;
    I s2=sq(s);I Zs=a2*Lam+a1+a3*s+a5*s2+sc*(A0.b+A4.b*s+A6.b*s2);
    if(stab){I tot=s*Zs+Bs*o.h*zeta;res=tot.l>0?1:0;out&=res;if(!out)break;continue;}
    if(Zs.l>0)res|=1;if(Zs.h<0)res|=2;
    if(!(res&3)){double th[6]={0,1,2,-1,0.5,-2};for(int i=0;i<6;i++){I T=I(th[i])*zz; // s Z' + T Z
        I dZ=(T-I(2)*zz)*a2*Lam+(T-zz)*a1+(T+I(1)-zz)*a3*s+(T+I(2)-zz)*a5*s2+sc*(T*A0.b+(T+I(1))*A4.b*s+(T+I(2))*A6.b*s2);if(dZ.l>0){res|=4;break;}}}
  }
  // S >= 0 for all 0<p<=f/zeta, delta=1 and delta=n-4
  I g=o.be*j;I K=I(2*(n+1))*g-I(n+3);I p=v*rho;{I p2=I(max(f.l,0.0),f.h)/zeta;if(zeta.l>0)p=I(max(p.l,p2.l),min(p.h,p2.h));}{I X=v*r0h+(z1h-kh)*voz;I p3=v-(near?o.e:Lam)*X;p=I(max(p.l,p3.l),min(p.h,p3.h));if(p.h<p.l)p.h=p.l;}if(p.l<0)p.l=0;
  I Tt=j*(s*sc-o.bet*sc*onn+nn*o.be*(v*r0h+(z1h-kh)*voz));I Tabs=g*(nn+I(1)-nn*p)-I(1);
  I A2=I(2)*gh-eg*gh-phi2h;double eU,eL=-INF;bool have=false; // bounds for (f/zeta^2-1) sc/eps
  I tz=I(1)-I(2)*ze2*inv(o.itau);
  if(tz.h<=0){double vv=A2.h>0?voz.h*voz.h:voz.l*voz.l;eU=up(up(A2.h*vv));have=true;if(near&&useW&&o.e.h>0){I tau=inv(o.itau);I br=voz*koz*(I(1)-I(2)*tau*ze2)-sq(I(1)-ze2*voz);double ad=br.h<0?up(br.h/o.e.h):0;
    I b2=sq(voz)*I(max(o.kt.l,0.0))*(I(1)-I(2)*tau*ze2);if(v.h>0&&b2.h<0)ad=min(ad,up(b2.h/v.h));eU=up(eU+ad);}}
  if(!near||(zeta.l>0)){I full=sq(voz)*A2+voz*(kh-I(2)*z1h*ze2)/zeta-z1h*o.z1/sq(zeta);if(!have||full.h<eU)eU=full.h;have=true;eL=full.l;}
  bool okS=have&&p.h<1.0+1.0/n; // S_A decreases in p only for p<(n+1)/n
  bool br1=true;I fp(max(f.l,0.0),f.h);
  if(K.h>0){I Kp(max(K.l,0.0),K.h);I den=g*I(n+1)*(I(n+1)+I(N)*j)-I(2*n*N)*g*j*p;if(den.l<=0)br1=false;else{I f2=I(2)*Kp*p/den;if(!(f2.h<=fp.l))br1=false;}}
  int des[2]={1,n-4};
  if(okS&&br1){for(int i=0;i<2;i++){I de(des[i]);I Kd=K-de;I e1(eL,eU);I tm=(Kd.h<=0)?I((Kd*I(eU)).l,INF):Kd*e1;I be4=I(4)+I(N)*(I(1)-p*j)+de*(I(2)+Tabs);I S=Tt*be4-I(N)*o.bet*sc*p*j;double lo=dn(S.l+tm.l);if(i==0){dbgS=I(lo,INF);dbg|=2;}if(!(lo>=0)){okS=false;break;}}}
  else okS=false;
  if(!okS&&zeta.l>0&&p.h<1.0+1.0/n){ // unscaled form with f# = max(f,f2)
    I e1=near?voz*rho:fp/sq(zeta);{I e2=fp/sq(zeta);e1=I(max(max(e1.l,e2.l),0.0),min(e1.h,e2.h));}
    I fs=fp;bool ok=true;I body=g*(sq(I(n+1))*(I(1)-p)-I(N)*j*p*(nn+I(1)-nn*p));I S2;
    if(K.h>0){I Kp(max(K.l,0.0),K.h);I den=g*I(n+1)*(I(n+1)+I(N)*j)-I(2*n*N)*g*j*p;if(den.l<=0)ok=false;else{I f2=I(2)*Kp*p/den;fs=hullmax(fp,f2);
        I t1=fs.l>0?sq(p)/fs:I(0,INF);t1=I(t1.l,min(t1.h,e1.h));if(t1.h<t1.l)t1.h=t1.l;S2=body+(K.l>=0?I((K*t1).l,INF):I(min(0.0,(I(K.l)*e1).l),INF));}}
    else S2=body+K*e1;
    if(ok){I A=sq(g*(nn+I(1)-nn*p))-e1;okS=true;for(int i=0;i<2;i++){I S=S2+I(des[i])*A;if(!(S.l>=0))okS=false;}}
  }
  if(okS)res|=8;
  
  if(res&3)res|=4;out&=res;if(!(out&12))break;}
  return out;}
// r^2 lambda = Lam is split further where eps may be 0
static int cell(const Q&o,bool near,double a,double bb,bool stab){if(near)return cell1(o,near,a,bb,stab,0,2,0);
  double w[2]={0,0};int r=cell1(o,near,a,bb,stab,0,2,w);if(r&16)return r;int M=(int)ceil((w[1]-w[0])/0.03);if(M<1)M=1;int out=15;bool any=false;
  for(int i=0;i<M;i++){r=cell1(o,near,a,bb,stab,w[0]+(w[1]-w[0])*i/M*(1-1e-15),i==M-1?w[1]:(w[0]+(w[1]-w[0])*(i+1)/M)*(1+1e-15),0);if(r&16)continue;any=true;if(r&3)r|=4;out&=r;if(!out)return 0;}
  return any?out:16;}
static long ncell;static bool DIAG=false;
// mode 0: every zero upward and S>=0 ; 1: Z>0 everywhere ; 2: Z<0 everywhere ; 3: stable curve
static bool sweep(const Q&o,bool near,double a,double b,int mode,int depth){ncell++;int r=cell(o,near,a,b,mode==3);
  if(r&16)return true;bool good=mode==0?((r&7)&&(r&8)):mode==1?(r&1):mode==2?(r&2):(r&1);if(good)return true;if(depth==0){if(DIAG)printf("   mode %d fails on %s [%.6g,%.6g] bits %d\n",mode,near?"v":"t",a,b,r);return false;}
  double m=.5*(a+b);return near?(sweep(o,near,a,m,mode,depth-1)&&sweep(o,near,m,b,mode,depth-1)):(sweep(o,near,m,b,mode,depth-1)&&sweep(o,near,a,m,mode,depth-1));}
static bool all(const Q&o,int mode,int dep){static const double vs[]={0,.002,.01,.03,.06,.1,.16,.24,.34,.46,.58,.7,.8};double t0=pow(.2,1.0/N);
  double vm=.5,tc=0;(void)vm;
  for(int i=0;i<12;i++)if(!sweep(o,true,vs[i],vs[i+1],mode,dep))return false;
  double te=t0*(1+1e-12);for(int i=8;i>0;i--)if(!sweep(o,false,i==1?tc:te*(i-1)/8,te*i/8,mode,dep))return false;return true;}
// a hole whose U is <=0 everywhere has a growing mode, so it is not critical: k1+v_U(q-la R2(v_U))<=0 with v_U=(B-B1)/B
static bool noU(const Q&o,const Box&bx){I B1=I(n)/I(n-2);I vU=bx.corner?bx.r/o.B:(o.B-B1)/o.B;I vv=bx.corner?o.k1*vU:vU;if(vv.h>0.85||vv.l<0)return false;I R(R2pt(max(vv.l,0.0)).l,R2pt(vv.h).h);
  I w=(bx.corner?I(1):o.k1)+vU*(o.q-o.la*R);return w.h<0;}
static vector<Par> plist(int part){vector<Par> v;if(part==1){double z[]={.7,.4,1.0,.25};for(double x:z){v.push_back({.95,x,1});}v.push_back({.7,.7,1});}
  if(part==2){double T[]={.995,.95,.85,.7};for(double t:T)v.push_back({t,1e300,1});v.push_back({.95,.8,1});v.push_back({.95,.5,1});}
  if(part==3){double Bf[]={.8,.9,.95,.6,.7,.4,1.0,.25},T[]={1.0,.9,.8,.7,.6,.5};for(double bf:Bf)for(double t:T)v.push_back({t,1e300,bf});double Z[]={.9,.6,.4,.25};for(double z:Z){v.push_back({.95,z,1.0});v.push_back({.95,z,.9});}}
  return v;}

// ---- self-test: the formulas with the division by eps done by hand against direct evaluation in long double
typedef long double R;
struct D{R Z,S,ze,f;};
static D direct(R B,R q,R la,R c,R b,R v,R d,R be){R nn=n,NN=N,s=1-v,z=2/NN,x=1+q-la,L=la*powl(s,-z),f=1-L-x*s+q*s*s,ze=1-b*L-c*s;D o;o.ze=ze;o.f=f;
  R Z=-2*NN*(nn+1)/nn*B*ze*ze+2*NN*B*f*ze+(1+B*s)*ze*(2*nn*x-(nn+1)*c-(3*nn-1)*q*s)-(nn+1)*c*(1+B*s)*f;o.Z=Z/ze+(1+B*s)*(NN-(nn+1)*b)*L/s;
  R g=be/(1+B*s),j=1/(1+B*s),p=f/ze,e=p*p/f;o.S=g*((nn+1)*(nn+1)*(1-p)-NN*j*p*(nn+1-nn*p)+2*(nn+1)*e)-(nn+3)*e+d*(g*g*(nn+1-nn*p)*(nn+1-nn*p)-e);return o;}
static int selftest(){force=true;srand(7);int nz=0,nw=0,ns=0,bad=0;double worst=0;for(int it=0;it<40000;it++){double u1=(rand()+.5)/RAND_MAX,u2=(rand()+.5)/RAND_MAX,u3=(rand()+.5)/RAND_MAX;Box b;b.corner=false;b.r=0;double B1=n/(n-2.0);
    b.e=I((n-B1)*(it%3?u1:u1*u1*u1*1e-2+1e-4)*.93);b.d=I(.45*u2);Par P={it%2?.95:.8,it%5?1e300:.8,it%7==0?.8:1.0};Q o=mk(b,P);if(o.skip||!o.ok)continue;double v=it%4?.79*u3+.001:.02*u3+1e-3;bool stab=P.bf<1;
    dbg=0;dbgZ=I(-INF,INF);int r=cell1(o,true,v,v,stab,0,2,0);if(r&16)continue;R e=o.e.l,B=n-e;R q=.5L*((R)o.q.l+o.q.h),la=.5L*((R)o.la.l+o.la.h),c=.5L*((R)o.c.l+o.c.h),bb=.5L*((R)o.b.l+o.b.h),be=.5L*((R)o.be.l+o.be.h);
    D d=direct(B,q,la,c,bb,v,1,be);R z=d.Z/e;double tol=1e-9*(1+fabs((double)z))+1e-11/(double)(e*v);if(dbgZ.h<INF){nz++;if(z<dbgZ.l-tol||z>dbgZ.h+tol){bad++;if(bad<4)printf("Z differs: %.12Lg in [%.12g,%.12g] v=%g e=%g\n",z,dbgZ.l,dbgZ.h,v,b.e.l);}worst=max(worst,dbgZ.h-dbgZ.l);}
    if((dbg&2)){ns++;R S=d.S/e;if(S<dbgS.l-tol-1e-11/(double)(e*v*v)){bad++;if(bad<8)printf("S below bound: %.12Lg < %.12g v=%g e=%g\n",S,dbgS.l,v,b.e.l);}}
    if((dbg&1)&&!stab&&e>.3&&v>.02){nw++;R h=1e-4L*v;R w=(direct(B,q,la,c,bb,v+h,1,be).Z/(v+h)-direct(B,q,la,c,bb,v-h,1,be).Z/(v-h))/(2*h)/e;if(w>dbgW.h+1e-4*(1+fabs((double)w))){bad++;if(bad<12)printf("derivative above bound: %.10Lg > %.10g v=%g e=%g\n",w,dbgW.h,v,b.e.l);}}
    // t cells: sign of Z and S
    double t=pow(1-v,1.0/N);if(v>.3){int r2=cell(o,false,t*(1-1e-13),t*(1+1e-13),stab);if(!(r2&16)){if(((r2&1)&&z<-tol)||((r2&2)&&z>tol)){bad++;if(bad<16)printf("t cell sign wrong v=%g e=%g z=%Lg r2=%d\n",v,b.e.l,z,r2);}}}
  }
  printf("RESULT n=%d self-test: Z %d, S %d, derivative %d comparisons, %d failed : %s\n",n,nz,ns,nw,bad,bad||nz<1000||ns<1000||nw<100?"FAILED":"OK");return bad||nz<1000||ns<1000||nw<100;}
static double S0,S1,DC,YB,YS; // delta0(B) = min(DC, S0+S1 y), y=(B-B1)/(n-B1)
static double d0f(double B){double y=(B-YB)/YS;return min(DC,S0+S1*y);}
int main(int c,char**V){if(c<4){puts("usage");return 2;}n=atoi(V[1]);N=n-1;int part=atoi(V[2]);long maxb=atol(V[3]);b0=I(N)/I(n+1);zz=I(2)/I(N);
  if(part==0)return selftest();
  double d0=n==6?.30:n==7?.38:n==8?.43:n==9?.47:.50;double Bone=n/(n-2.0),eb=(n-Bone)*(1-.06); // corner part covers B<=Ba
  double Ba=n-eb;YB=Bone;YS=n-Bone;DC=d0;S0=n==6?.05:n==7?.065:n==8?.08:n==9?.085:.09;S1=n==6?.35:n==7?.45:n==8?.55:n==9?.6:.65;vector<Box> st;vector<int> pr;
  if(part==4){ // holes with B<=Ba and r=(B-B1)/kappa1 >= 60: U<=0 between the horizons, because B/60+q-la R2(v_U)<0
    bool ok=true;int K=400;double k1m=(Ba-Bone)/60*(1+1e-9);for(int i=0;i<K&&ok;i++){I B=I((Bone+(Ba-Bone)*i/K)*(1-1e-12),(Bone+(Ba-Bone)*(i+1)/K)*(1+1e-12));I nn(n),e=nn-B;I ell=I(N)*(I(n+2)*B+nn)/(I((n+1)*n*n)*(I(1)+B));I ib=I(n+1)*B/(I(n+1)*B+I(2*n)),fac=ib+I(n+1)/I(N);
      I k(0,k1m);I dl=k/(e*ell*fac),la=e*ell*(I(1)-dl),q=I(1)-e*ell*(I(n+1)/I(N)+dl*ib);I vU=(B-I(n)/I(n-2))/B;I R(R2pt(max(vU.l,0.0)).l,R2pt(vU.h).h);if(!((B/I(60)+q-la*R).h<0)){ok=false;printf("part 4 fails at B=%g\n",B.l);}}
    printf("RESULT n=%d D=%d part 4: %s\n",n,n+2,ok?"CLOSED":"NOT CLOSED");return ok?0:1;}
  if(part==5){ // control: with tau > tau_h the barrier is on the wrong side near r_h; no box may close
    int closed=0,tried=0;for(int i=0;i<6;i++)for(int k=0;k<6;k++){Box b;b.corner=false;b.r=0;double e=(n-Bone)*(.05+.13*i),d=.02+.05*k;b.e=I(e,e+1e-4);b.d=I(d,d+1e-4);Q o=mk(b,Par{1.2,1e300,1});if(o.skip||!o.ok)continue;
      bool wrong=false,neg=false;for(int a=1;a<400;a++){R v=(a/400.0L)*(a/400.0L);D d0=direct(n-e,.5L*((R)o.q.l+o.q.h),.5L*((R)o.la.l+o.la.h),.5L*((R)o.c.l+o.c.h),.5L*((R)b0.l+b0.h),v,1,.5L*((R)o.be.l+o.be.h));if(d0.f<=0)break;if(d0.Z<-1e-9)neg=true;if(neg&&d0.Z>1e-9)wrong=true;}
      if(!wrong)continue;tried++;if(all(o,0,5))closed++;}
    printf("RESULT n=%d D=%d control: %d of %d wrong barriers accepted : %s\n",n,n+2,closed,tried,(closed==0&&tried>=8)?"OK":"FAILED");return (closed==0&&tried>=8)?0:1;}
  if(part==6){ // trial: how many small random boxes close (no proof, a forecast). usage: certify n 6 count width
    double wd=c>4?atof(V[4]):1e-3;srand(c>5?atoi(V[5]):3);long cnt=atol(V[3]);for(int pt=1;pt<=3;pt++){vector<Par> pl=plist(pt);int ok=0,tr=0,sh=0;ncell=0;for(long it=0;it<cnt;it++){double u=(rand()+.5)/RAND_MAX,w=(rand()+.5)/RAND_MAX;if(it%4==0)u*=u*u*.01;if(it%4==1)w*=w*w*.01;if(it%8==4)w=0;if(it%16==9)u=0;Box b;b.corner=pt==1;b.r=0;
        if(pt==1){b.d=I(w,w+wd);b.r=I(60*u*u,60*u*u+wd*(10+60*u*u));}else{double E=pt==2?eb:n-Bone;double e=E*u*(1-wd);b.e=I(e,e+E*wd);double D=d0f(n-b.e.h);b.d=pt==3?I(dn(d0f(n-b.e.h)),up(d0f(n-b.e.l))):I(D*w,min(D,D*w+D*wd));}
        bool dn_=false,skip=false;for(size_t i=0;i<pl.size()&&!dn_;i++){Q o=mk(b,pl[i]);if(o.skip||(pt==1&&(o.B.l>Ba||o.dl.l>=d0f(o.B.h)))){skip=true;break;}if(!o.ok)continue;if(pt!=3&&noU(o,b)){dn_=true;break;}if(all(o,pt==3?3:0,5)||(pt!=3&&i==0&&(all(o,1,5)||all(o,2,5))))dn_=true;}
        if(skip)continue;tr++;if(dn_)ok++;else if(sh++<4)printf("  part %d not closed: e %.6g d %.6g r %.6g\n",pt,b.e.l,b.d.l,b.r.l);}
      printf("trial part %d width %g: %d of %d closed, cells %ld\n",pt,wd,ok,tr,ncell);}
    return 0;}
  if(c>8){DIAG=true;Box b;b.corner=part==1;I w1(atof(V[4]),atof(V[5])),w2(atof(V[6]),atof(V[7]));b.d=w2;if(b.corner)b.r=w1;else b.e=w1;vector<Par> pl=plist(part);for(size_t i=0;i<pl.size();i++){Q o=mk(b,pl[i]);printf("par %g %g %g: ok %d skip %d q [%g,%g] la [%g,%g] k1 [%g,%g] itau [%g,%g] c [%g,%g] B [%g,%g] dl [%g,%g] noU %d\n",pl[i].t,pl[i].zm,pl[i].bf,o.ok,o.skip,o.q.l,o.q.h,o.la.l,o.la.h,o.k1.l,o.k1.h,o.itau.l,o.itau.h,o.c.l,o.c.h,o.B.l,o.B.h,o.dl.l,o.dl.h,(int)noU(o,b));if(o.ok&&!o.skip){if(part==3)all(o,3,5);else{all(o,0,5);}}}return 0;}
  if(part==1){double km=1;double rm=60;for(int i=0;i<16;i++)for(int k=0;k<8;k++){Box b;b.corner=true;b.d=I(km*i/16,km*(i+1)/16);b.r=I(rm*k/8,rm*(k+1)/8);st.push_back(b);pr.push_back(0);}}
  else if(part==2){for(int i=0;i<16;i++)for(int k=0;k<8;k++){Box b;b.corner=false;b.r=0;b.e=I(eb*i/16,eb*(i+1)/16);b.d=I(d0*k/8,d0*(k+1)/8);st.push_back(b);pr.push_back(0);}}
  else for(int i=0;i<64;i++){Box b;b.corner=false;b.r=0;b.e=I((n-Bone)*i/64,(n-Bone)*(i+1)/64);b.d=I(dn(d0f(n-b.e.h)),up(d0f(n-b.e.l)));st.push_back(b);pr.push_back(0);}
  if(c==6){int ix=atoi(V[4]),ct=atoi(V[5]);vector<Box> s2;for(size_t i=0;i<st.size();i++)if((int)(i%ct)==ix)s2.push_back(st[i]);st=s2;pr.assign(st.size(),0);}
  vector<Par> pl=plist(part);long nb=0,cl[5]={0},open=0;bool ctl=c>5;(void)ctl;
  while(!st.empty()&&nb<maxb){Box b=st.back();int p0=pr.back();st.pop_back();pr.pop_back();nb++;bool done=false;int used=p0;
    for(size_t i=0;i<pl.size()&&!done;i++){int k=(p0+i)%pl.size();Q o=mk(b,pl[k]);if(o.skip){cl[0]++;done=true;break;}
      if(part==1&&o.B.l>Ba*(1+1e-12)){cl[0]++;done=true;break;} if(part!=3&&o.dl.l>=d0f(o.B.h)*(1+1e-12)){cl[0]++;done=true;break;}
      if(part==3&&o.q.h<=0){cl[0]++;done=true;break;}
      if(!o.ok)continue;if(part!=3&&noU(o,b)){cl[1]++;done=true;break;}
      int dep=5;
      if(part==3){if(all(o,3,dep)){cl[4]++;done=true;}}
      else if(all(o,0,dep)){cl[2]++;done=true;}else if(i==0&&(nb%8==0)){if(all(o,1,dep)){cl[3]++;done=true;}else if(all(o,2,dep)){cl[4]++;done=true;}}
      if(done)used=k;if(i>=(part==3?55:(b.d.h-b.d.l<0.02?5:1)))break;}
    if(done)continue;
    double we=b.corner?0:(b.e.h-b.e.l)/(n),wd=(b.d.h-b.d.l)/(b.corner?1:d0),wr=b.corner?(b.r.h-b.r.l)/(10+b.r.l):0;
    if(max(we,max(wd,wr))<1e-5){open++;if(open<5)printf("OPEN e[%.6g,%.6g] d[%.6g,%.6g] r[%.6g,%.6g]\n",b.e.l,b.e.h,b.d.l,b.d.h,b.r.l,b.r.h);continue;}
    Box x=b,y=b;if(wr>=max(we,wd)){double m=.5*(b.r.l+b.r.h);x.r.h=m;y.r.l=m;}else if(part!=3&&wd>=we){double m=.5*(b.d.l+b.d.h);x.d.h=m;y.d.l=m;}else if(b.corner){double m=.5*(b.d.l+b.d.h);x.d.h=m;y.d.l=m;}else{double m=.5*(b.e.l+b.e.h);x.e.h=m;y.e.l=m;if(part==3){x.d=I(dn(d0f(n-x.e.h)),up(d0f(n-x.e.l)));y.d=I(dn(d0f(n-y.e.h)),up(d0f(n-y.e.l)));}}
    st.push_back(x);pr.push_back(used);st.push_back(y);pr.push_back(used);}
  for(size_t i=0;i<st.size()&&i<3;i++)printf("left e[%.4g,%.4g] d[%.4g,%.4g] r[%.4g,%.4g]\n",st[i].e.l,st[i].e.h,st[i].d.l,st[i].d.h,st[i].r.l,st[i].r.h);
  if(!st.empty()){Box&b=st.back();printf("top  e[%.6g,%.6g] d[%.6g,%.6g] r[%.6g,%.6g]\n",b.e.l,b.e.h,b.d.l,b.d.h,b.r.l,b.r.h);}
  printf("RESULT n=%d D=%d part %d: boxes %ld, no hole %ld, U<=0 %ld, two-sided %ld, Z>0 %ld, Z<0 or stable %ld, open %ld, left %zu, cells %ld : %s\n",n,n+2,part,nb,cl[0],cl[1],cl[2],cl[3],cl[4],open,st.size(),ncell,(open==0&&st.empty())?"CLOSED":"NOT CLOSED");
  return (open==0&&st.empty())?0:1;}
