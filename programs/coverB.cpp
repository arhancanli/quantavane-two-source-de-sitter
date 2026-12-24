// Second program for the same statement as certL.cpp, for one n = D-2 at a time. Written separately from the formulas of README.md, section "Second program":
// other hole coordinates (e = 1-B/n and l = lambda/e), other cells, other logic (from the hole outwards), other interval arithmetic (hardware rounding upwards, lower ends stored with a minus sign).
// usage: coverB n test | coverB n control | coverB n cover i m ; exit code 1 if anything fails or stays open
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
static V powi(V a,int k){V r(1);while(k){if(k&1)r=r*a;a=a*a;k>>=1;}return r;}
// ---------- constants of the dimension
static int n,N;static V mu,b,rho,z,p1,p3,p4,m1,m2; // p1 = 1+mu, p3 = 1+3mu, p4 = 1+4mu-mu^2, m1 = 1-mu, m2 = 1-2mu
static double fN;static V rootN(double s){if(s<=0)return V(0);if(s>=1)return V(1);double g=pow(s,1.0/N);double d=1e-15;for(;;d*=4){double l=g*(1-d),h=g*(1+d);if(powi(V(l),N).h<=s&&powi(V(h),N).lo()>=s)return V(l,h);}} // l^N <= s <= h^N is checked
static void setn(int k){n=k;N=n-1;V nn(n);mu=rec(nn);b=V(n-1)/V(n+1);rho=V(n+1)/V(n-1);z=V(2)/V(n-1);p1=V(1)+mu;p3=V(1)+V(3)*mu;p4=V(1)+V(4)*mu-mu*mu;m1=V(1)-mu;m2=V(1)-V(2)*mu;fN=N;}
// ---------- one box of holes with one barrier; wK type: c_p = z~-wK (then ze(1) = w k1); phi type: c_p = phi (z~-K)
struct Hole{bool none;double w,phi;V e,l,be,nu,a0,aG,K,la,La,D,qh,xh,yh,c1,ch,c10,ch0,dc,zt,cp,z1,x1,q1,th1,gp,i0,B0;};
static bool geom(V e,V l,Hole&o){o.none=true;V I(1);o.e=e;o.l=l;o.be=I-e;o.nu=mu/o.be;o.a0=rec(I+V(2)*o.nu/p1);V G=(l-e)/o.be;o.K=V(2)*(I-o.nu)/m1-G*(o.a0+rho);if(o.K.h<0)return false;o.K=nneg(o.K);
  o.aG=o.a0*G;o.la=e*l;o.qh=o.be+e*o.aG;if(o.qh.h<=0)return false;o.qh=nneg(o.qh);o.La=meet(I+e-e*G,(I-o.la)/o.be);if(o.La.h<=0)return false;o.La=nneg(o.La);o.D=o.La+o.nu; // a hole has la < 1
  o.x1=-(V(2)*o.nu*o.aG/p1);o.xh=V(2)+e*o.x1;o.q1=o.aG-I;o.yh=(o.La+o.nu*(I+o.la))/p1;
  o.c1=(l*(V(3)*mu*o.nu-o.nu-sqr(m1)*o.La)-V(2)*o.nu*o.yh*o.aG)/(p1*o.D);o.ch=I+e*o.c1;o.c10=o.c1;o.ch0=o.ch;o.dc=V(0);o.zt=o.yh*(I+o.nu*(V(2)*o.aG/p1-o.be*l)/o.D);
  V g=o.aG/o.be;o.gp=nneg(g);o.i0=o.gp/(I+root(I+e*o.gp));o.th1=p1/(I+o.nu);o.B0=V(2)*b-I-o.nu*o.la/o.D+V(2)*e*g*o.nu/(p1*o.D);o.none=false;return true;}
static void barrier(Hole&o,double w,double phi){o.c1=o.c10;o.ch=o.ch0;o.dc=V(0);o.w=w;o.phi=phi;o.cp=phi<0?o.zt-V(w)*o.K:V(phi)*(o.zt-o.K);o.z1=phi<0?V(w)*o.K:o.zt-o.cp;} // ze(1) = e beta z1
static void barrier0(Hole&o,double Z){o.cp=V(0);o.ch=o.yh-V(Z)/o.be;o.c1=(o.ch-V(1))/o.e;o.dc=o.ch-o.ch0;o.z1=V(Z)/(o.e*o.be);} // c' = 0, ze(1) = Z, only for signs of W and e not small
struct Ans{bool out=false,sh=false,sz=false,neg=false,pos=false,strict=false;V vs2h,vsah,vs2z,vsaz,vW;};
static const int SH=1,SZ=2,SW=4; // what is asked for
// needed when the coefficient of p^2/f is positive: value at the vertex; T = beta t times U, U > 0
static bool vertex(const Hole&o,const V&TU,const V&U,const V&s,const V&m0,const V&mm,const V&A1,const V&p){V C=V(2)*p1*m0-p3*(V(1)+o.e*o.i0);if(C.h<=0)return true;
  V r=TU*A1+m1*TU*TU*(o.nu/U)+p*(V(2)*o.be*sqr(m0)*U+m1*m0*TU+p4*mm*U/(V(2)*(o.nu+s)))-o.be*U*(V(2)*p1*m0-p3);return ge0(r);}
static double REQ=0;
// ---------- far cells: s, t = r_h/r, L and A = L/(e+L) as intervals
static Ans far(const Hole&o,V s,V t2,V L,V A,int ask){Ans r;V I(1),e=o.e;V H=nneg(I-A);V phi=(I-L)/o.be,f=phi-o.xh*s+o.qh*sqr(s);if(f.h<0){r.out=true;return r;}f=nneg(f);
  V ns=o.nu+s,m0=meet(o.nu/ns,V(0,1)),mm=meet(s/ns,I-m0),A1=p4*mm+V(4)*mu*m0,co=V(2)*p1*m0-p3,v=I-s,h=e+o.be*v,Wt=e+L,Al=meet(A-o.l*H,A*(I-t2));
  if(ask&SH){V T=e/(I+o.nu),M=A+H*(o.x1*o.be*s-o.be*o.aG*sqr(s)),pp=o.th1*v;V eps=(M-H*(ns/(I+o.nu))*(h+pp))/f;
    r.vs2h=H*A1/(I+o.nu)+o.nu*m1*H*e/sqr(I+o.nu)+eps*co-p3*o.i0*H*sqr(pp)/f;V u=v*o.K*H-Al/o.be+H*o.l*(z/o.be)*v,u2=u+sqr(v)*H*o.aG;r.vsah=V(mn(u.lo(),u2.lo()),mn(u.h,u2.h));
    r.sh=f.lo()>0&&r.vs2h.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsah)&&vertex(o,T,I,s,m0,mm,A1,pp);if(r.sh&&ask==SH)return r;}
  if(ask&(SZ|SW)){V y=phi+V(2)*o.nu*L/p1,ze=y-s*(o.ch+e*o.cp*s);if(ze.lo()<=0)return r;
    if(ask&SZ){V in=o.x1-o.aG*s-o.c1*h-o.cp*s*h,Nn=A*(V(2)*m0/p1+b*mm)+H*mm*in,zz=o.be*ze,Nm=(A*(V(2)*o.nu/p1+b*s)+H*s*in)/ze,ez=A*b+H*o.be*s*(o.c1+o.cp*s)-Nm,p=meet(f/ze,V(0,INFINITY)),TU=Wt*Nn;
      r.vs2z=Nn*A1+m1*Wt*sqr(Nn)*(o.nu/ze)+ez*co-p3*o.i0*H*p;r.vsaz=V(2)*Nn*zz+Wt*sqr(Nn)-zz*ez-sqr(zz+TU)*H*o.gp/(I+e*o.gp);
      r.sz=gt0(zz+TU)&&r.vs2z.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsaz)&&vertex(o,TU,ze,s,m0,mm,A1,p);}
    if(ask&SW){V Bq=b*m1*phi+o.nu*o.B0,T1=V(2)*o.be/mu*sqr(m0)*Al*Bq,F2=V(2)*(V(3)-V(2)*mu)*o.ch-m1/o.be,F3=m1*o.qh/o.be;
      V E2=p1*(rec(o.be)-o.c1)+o.ch*(p1*o.c1-m1*o.x1)+y*(V(2)*o.be*o.x1-V(4)-(V(3)-mu)*o.q1)-o.cp*(V(2)*o.nu+(V(3)-mu)*phi);
      V Z3=V(2)*o.nu*p1*o.ch+o.nu*(V(6)-V(8)*mu)-(I+V(5)*mu-V(4)*sqr(mu))*phi;V E3=p1*(o.c1-(I+o.q1)/o.be)+o.ch*(V(2)*m1*(o.nu*o.qh+mu*o.q1)+m1*o.x1-p1*m2*o.c1)+o.cp*Z3;
      V W4=o.cp*(o.nu*(p1*e*o.cp+m1*o.qh)+V(2)*m1*o.xh-V(2)*p1*m2*o.ch),W5=-(o.cp*(p1*m2*e*o.cp+m1*o.qh));
      r.vW=mm*m0*(H*E2+A*F2)+sqr(mm)*(H*(E3+s*(W4+s*W5))+A*F3)-T1;if(o.dc.h!=0||o.dc.m!=0)r.vW=r.vW-V(2)*o.dc*sqr(m0)*(phi+o.nu)*H/(o.nu*e);r.neg=le0(r.vW);r.pos=ge0(r.vW);r.strict=r.vW.h<0||r.vW.m<0;}}
  return r;}
// ---------- near cells: v = 1-s in [va,vb]; al = eK/(eK+v), ae = K/(eK+v)
static V Rt(double v){V c(1),p(1),S(0),x(v);int k=2;for(;k<90;k++){c=k==2?(z+V(1))/V(2):c*(z+V(k-1))/V(k);S=S+c*p;p=p*x;}V tail=c*p/(V(1)-x);S.h=(S+tail).h;return S;} // sum (z+1)...(z+k-1) v^(k-2)/k!, coefficients fall
static Ans near(const Hole&o,V v,V R,V al,V ae,int ask){Ans r;V I(1),e=o.e,s=I-v,an=nneg(I-al),zR=(z/o.be)*R,rv=(z/o.be)*(I+v*R),F=o.qh-o.la*zR,Dn=al+an*F;if(Dn.h<0){r.out=true;return r;}Dn=nneg(Dn);
  V ns=o.nu+s,m0=o.nu/ns,mm=meet(s/ns,I-m0),A1=p4*mm+V(4)*mu*m0,co=V(2)*p1*m0-p3;
  if(ask&SH){V T=e/(I+o.nu),X=(o.th1+o.be)/(I+o.nu)-o.be*o.aG+o.l*o.be*zR,eps=(an*X-o.be*ae)/Dn;r.vs2h=A1/(I+o.nu)+o.nu*m1*e/sqr(I+o.nu)+eps*co-p3*o.i0*sqr(o.th1)*an/Dn;
    V u=ae-an*o.l*zR,u2=u+an*o.aG;r.vsah=V(mn(u.lo(),u2.lo()),mn(u.h,u2.h));r.sh=r.vs2h.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsah)&&vertex(o,T,I,s,m0,mm,A1,o.th1*v);if(r.sh&&ask==SH)return r;}
  if(!(ask&(SZ|SW)))return r;V w(o.w),Bl=b*o.l,zs=o.c1+o.cp*(V(2)-v)-Bl*rv,z2=I+e*zs,Zn=w*al+an*z2;if(Zn.lo()<=0)return r;
  if(ask&SZ){V Phi=o.be*o.c1-o.aG+o.be*o.cp*(V(2)-v)-o.be*Bl*rv+o.l*zR,P=I+((w*o.be-I)*v*ae+an*v*Phi)/Zn,T=e*P/ns,Psi=o.aG-o.l*zR-o.be*zs*(V(2)+e*zs),Zq=sqr(Zn);
    V eps=(an*ae*(I-V(2)*w*o.be*z2)-o.be*sqr(w)*al*ae+sqr(an)*Psi)/Zq,bE=an*Dn/Zq,Tb=P/ns;r.vs2z=Tb*A1+o.nu*m1*e*sqr(Tb)+eps*co-p3*o.i0*bE;
    r.vsaz=V(2)*o.be*Tb+e*sqr(Tb)-o.be*eps-sqr(o.be+T)*o.gp/(I+e*o.gp);r.sz=gt0(o.be+T)&&r.vs2z.lo()>=REQ*o.l.lo()*o.be.h&&ge0(r.vsaz)&&vertex(o,T,I,s,m0,mm,A1,v*Dn/Zn);}
  if(ask&SW){V k=p1*(o.nu-m2*s),kk=m1*(s-o.nu),J=m1*(V(4)*o.qh-o.xh-V(2)*o.qh*v)-V(2)*mu*o.la*rv,Lm=o.l*(I+o.be*v*rv),Hh=m1*s*(o.ch+V(2)*e*o.cp*s)+V(2)*o.nu*(I-b*e*Lm);
    V Pq=k*sqr(w)+ns*w*m1+v*w*kk,Rq=V(2)*w*z2*k+v*kk*(z2+w*F)+ns*(w*J+m1*z2-Hh),Fs=o.q1-o.l*zR,Js=m1*((V(4)-V(2)*v)*o.q1-o.x1)-V(2)*mu*o.l*rv,Hs=m1*s*(o.c1+V(2)*o.cp*s)+V(2)*o.nu*(I-b*Lm);
    V Ce=k*zs*(I+z2)+p1*o.nu+v*(kk*(Fs*z2+zs)-m1*o.nu)+ns*(zs*J+Js-Fs*Hh-Hs)+o.nu*(m1*s-V(2)*mu);
    r.vW=ae*(al*Pq+an*Rq)+sqr(an)*Ce;r.neg=le0(r.vW);r.pos=ge0(r.vW);r.strict=r.vW.h<0||r.vW.m<0;}
  return r;}
// sign of W near the hole for a barrier with ze(1) = e beta z1 > 0 (needs e > 0): W mu nu/ze^2
static Ans nearsign(const Hole&o,V v,V R){Ans r;V I(1),e=o.e,s=I-v,zR=(z/o.be)*R,rv=(z/o.be)*(I+v*R),F=o.qh-o.la*zR,Dn=e*o.K+v*F;if(Dn.h<0){r.out=true;return r;}Dn=nneg(Dn);V z2=o.ch+e*o.cp*(V(2)-v)-b*o.la*rv,ze=e*o.z1+v*z2;if(ze.lo()<=0)return r;
  V g=v*Dn/ze,J=m1*(V(4)*o.qh-o.xh-V(2)*o.qh*v)-V(2)*mu*o.la*rv,Hh=m1*s*(o.ch+V(2)*e*o.cp*s)+V(2)*o.nu*(I-b*o.la*(I+o.be*v*rv));
  r.vW=p1*(o.nu-m2*s)+m1*(s-o.nu)*g+(o.nu+s)*((m1*e*o.K+v*J)-g*Hh)/ze;r.neg=le0(r.vW);r.pos=ge0(r.vW);r.strict=r.vW.h<0||r.vW.m<0;return r;}
// ---------- the range between the horizons, from the hole outwards, as a list of pieces; each piece is a parameter u in [0,1] mapped to a cell
//  0: al from 1 down to 0 with ae >= M (0 < v <= v0)   1: ae from Mtop down to its least value (0 < v <= v0)   2: v from v0 to 1/2   3: s from 1/2 down to s2   4: s <= s2, L <= L1, A from 0 to 1   5: s <= s2, L from L1 to 1
struct Piece{int k;double a,b;};                      // position runs from a to b
struct Range{vector<Piece> p;double v0,M,L1,s2;V aemin;};
static double SKIP=0;static long gaps=0;
static Range pieces(const Hole&o,bool sign){Range R;R.s2=2e-4;R.L1=.05;double kh=o.K.h,kl=o.K.lo();if(sign){R.v0=0;R.M=0;R.p.push_back({2,0,.5});}
  else{R.v0=kl>.6*kh?mn(.02,.04*kl):mn(.06,8*kh);if(R.v0<=0)R.v0=1e-3;R.aemin=V(kl)/(o.e*V(kh)+V(R.v0));double lo=R.aemin.lo(),top=o.e.lo()>0?rec(o.e).h:INFINITY;R.M=mx(6,3*lo);if(top>R.M){R.p.push_back({0,1,0});}else R.M=mx(top,lo);R.p.push_back({1,R.M,mx(lo,0)});R.p.push_back({2,R.v0,.5});}
  R.p.push_back({3,.5,R.s2});R.p.push_back({4,0,1});R.p.push_back({5,R.L1,1});return R;}
struct Need{int mode;bool bar,strict,broken;double front;}; // mode 0: (S); 1: W <= 0 everywhere; 2: W >= 0 everywhere. front: end of the last accepted cell, the next one must start there
static long ncell=0;static double Rkey[4096];static V Rval[4096];static void clearR(){for(double&x:Rkey)x=-1;}static V Rc(double v){unsigned long q;memcpy(&q,&v,8);unsigned i=(unsigned)((q*0x9E3779B97F4A7C15ul)>>52);if(Rkey[i]!=v){Rkey[i]=v;Rval[i]=Rt(v);}return Rval[i];}
static Ans cell(const Hole&o,const Range&R,int k,double a,double c,int ask,bool sign){ncell++;double lo=mn(a,c),hi=mx(a,c);
  if(k<=2){V v,al,ae;if(k==2){v=V(lo,hi);if(sign)return nearsign(o,v,V(Rc(lo).lo(),Rc(hi).h));V kl(o.K.lo()),kh(o.K.h);ae=V((kl/(o.e*kl+V(hi))).lo(),(kh/(o.e*kh+V(lo))).h);al=meet(o.e*ae,V(0,1));}
    else{v=V(0,R.v0);if(k==0){al=V(lo,hi);ae=V(R.M,o.e.lo()>0?(V(hi)/o.e).h:INFINITY);if(o.e.h>0)ae.m=mn(ae.m,-(V(lo)/o.e).lo());if(ae.h<ae.lo()){Ans x;x.out=true;return x;}}else{ae=V(lo,hi);V q=o.e*ae;al=meet(q,V(0,1));if(q.lo()>1){Ans x;x.out=true;return x;}}}
    return near(o,v,V(Rc(v.lo()).lo(),Rc(v.h).h),al,ae,ask);}
  V s,t2,L,A;Ans x;x.out=true;
  if(k==3){s=V(lo,hi);t2=V(sqr(rootN(lo)).lo(),sqr(rootN(hi)).h);L=meet(o.la/t2,V(0,1));if(L.h<L.lo())return x;V q=o.l/t2;A=V((V(q.lo())/(V(1)+V(q.lo()))).lo(),q.h<INFINITY?(V(q.h)/(V(1)+V(q.h))).h:1);}
  else{double ts=sqr(rootN(R.s2)).h;if(k==4){A=V(lo,hi);L=V(0,R.L1);V H=V(1)-A;if(lo>0)L.h=mn(L.h,(o.e*A/H).h);if(L.h<0)return x;t2=V(0,ts);if(lo>0)t2.h=mn(ts,(o.l*H/A).h);if(hi<1)t2.m=mn(t2.m,-(o.l*H/A).lo());V a1=V(o.l.lo())/(V(o.l.lo())+V(ts));if(hi<a1.lo())return x;}
    else{L=V(lo,hi);A=V((V(lo)/(V(o.e.h)+V(lo))).lo(),(V(hi)/(V(o.e.lo())+V(hi))).h);t2=V(0,mn(ts,(o.la/V(lo)).h));t2.m=mn(0,-(o.la/V(hi)).lo());}
    if(t2.lo()>t2.h||o.la.lo()>L.h)return x; // L >= lambda
    V t=root(t2);if(N%2==0)s=powi(t2,N/2);else s=powi(t2,N/2)*t;s.m=mn(s.m,0);s.h=mn(s.h,(V(R.s2)*V(1+1e-12)).h);A=meet(A,V(0,1));}
  return far(o,s,t2,L,A,ask);}
// recursion on one piece; the accepted cells must follow each other without a gap
static inline void take(Need&S,double a,double c){if(a!=S.front)S.broken=true;S.front=c;}
static bool run(const Hole&o,const Range&R,Need&S,int k,double a,double c,int dep){bool sign=S.mode>0;Ans r;
  if(!sign&&!S.bar){r=cell(o,R,k,a,c,SH,false);if(r.out||r.sh){take(S,a,c);return true;}}
  else{r=cell(o,R,k,a,c,sign?SW:SH|SZ|SW,sign);if(r.out){take(S,a,c);return true;}if(sign?(S.mode==1?r.neg:r.pos):(r.neg&&(r.sz||r.sh))){S.strict=S.strict||r.strict;take(S,a,c);return true;}if(sign&&(S.mode==1?r.vW.lo()>0:r.vW.h<0))return false;}
  if(dep==0){if(!sign&&!S.bar){S.bar=true;return run(o,R,S,k,a,c,3);}return false;}
  double l=mn(a,c),h=mx(a,c),m=(!sign||k==3)&&k>=1&&k<=3&&l>0&&h>4*l?std::sqrt(l*h):.5*(a+c),m2_=m;if(SKIP==7&&k==3&&dep==9)m2_=m*(1-1e-9); // control
  return run(o,R,S,k,a,m,dep-1)&&run(o,R,S,k,m2_,c,dep-1);}
static bool range(const Hole&o,int mode){bool sign=mode>0;Range R=pieces(o,sign);Need S;S.mode=mode;S.bar=false;S.strict=false;S.broken=false;S.front=0;
  // the pieces must join: 0 and 1 at ae = M, 1 and 2 at v = v0, 2 and 3 at s = 1/2, 3 and 4,5 at s = s2, 4 and 5 at L = L1
  bool join=true;for(size_t i=0;i<R.p.size();i++){const Piece&q=R.p[i];if(q.k==0)join=join&&q.a==1&&q.b==0;if(q.k==1)join=join&&q.a==R.M&&q.b<=mx(0,R.aemin.lo());if(q.k==2)join=join&&q.a==R.v0&&q.b==.5;if(q.k==3)join=join&&q.a==.5&&q.b==R.s2;if(q.k==4)join=join&&q.a==0&&q.b==1;if(q.k==5)join=join&&q.a==R.L1&&q.b==1;}
  int first=R.p[0].k;join=join&&(sign?first==2&&R.v0==0:first==0||(first==1&&o.e.lo()>0&&R.M>=rec(o.e).h));for(size_t i=1;i<R.p.size();i++)join=join&&R.p[i].k==R.p[i-1].k+1;join=join&&R.p.back().k==5;if(!join){gaps++;return false;}
  for(size_t i=0;i<R.p.size();i++){Piece q=R.p[i];S.front=q.a;int dep=q.k==3?11:9;double a=q.a,c=q.b;if((SKIP>0&&q.k==(int)SKIP)||(SKIP<0&&q.k==0))c=c+(a-c)*1e-7; // control: a small part at the end of the piece is left out
    if(!run(o,R,S,q.k,a,c,dep))return false;if(S.broken||S.front!=q.b){gaps++;return false;}}
  return !sign||S.strict;}
// ---------- one box of holes: 1 no hole / U without zero, 2 (S), 3 W <= 0, 4 W >= 0, 0 open
static long cnt[5];
static int decide(V e,V l){Hole o;if(!geom(e,l,o))return 1;{V sU=o.nu/m2;if(sU.h>1)sU.h=1;V v=nneg(V(1)-sU),Lm=o.la*(V(1)+v*(z+v*(z*(z+V(1))/V(2)))),f=V(1)-Lm-o.be*(o.xh*sU-o.qh*sqr(sU));if(f.h<0)return 1;}
  if(e.lo()>.25&&e.h-e.lo()<.02)for(double Z:{.1,.17,.06}){barrier0(o,Z);if(range(o,1))return 3;if(range(o,2))return 4;}
  double w1[]={.55,.25,-.4,.75};for(int i=0;i<4;i++){barrier(o,w1[i],-1);if(range(o,0))return 2;if(i==1&&e.h-e.lo()>.03)break;}
  if(e.lo()>.25){for(double w:{1.4,.9,2.5}){barrier(o,w,-1);if(o.z1.lo()>0&&range(o,2))return 4;}for(double f:{.5,.2,.8,0.}){barrier(o,0,f);if(o.z1.lo()>0&&range(o,1))return 3;}
    for(double Z:{.3,.03,.7}){barrier0(o,Z);if(range(o,1))return 3;if(range(o,2))return 4;}}
  return 0;}
struct HB{double a,b,c,d,w;};
static bool root(HB q,long lim,long&closed,long&open,double loss=0){vector<HB> st(1,q);double area=0;long k=0;bool ok=true;while(!st.empty()){if(++k>lim){open+=st.size();HB y=st.back();printf("  stopped at e [%.8g %.8g] l [%.8g %.8g]\n",y.a,y.b,y.c,y.d);return false;}HB x=st.back();st.pop_back();int r=decide(V(x.a,x.b),V(x.c,x.d));if(r){cnt[r]++;closed++;if(loss>0)loss=0;else area+=x.w;continue;}
    double be=mx(1-x.b,.01),de=(x.b-x.a)/be*1.4,dl=(x.d-x.c);if(de<1e-5&&dl<1e-5){open++;ok=false;if(open<=6)printf("  open e [%.9g %.9g] l [%.9g %.9g]\n",x.a,x.b,x.c,x.d);continue;}
    if(de>dl){double m=.5*(x.a+x.b);st.push_back({m,x.b,x.c,x.d,x.w/2});st.push_back({x.a,m,x.c,x.d,x.w/2});}else{double m=.5*(x.c+x.d);st.push_back({x.a,x.b,m,x.d,x.w/2});st.push_back({x.a,x.b,x.c,m,x.w/2});}}
  return ok&&area==1;}
// ---------- controls
static double rnd(){return rand()/(RAND_MAX+1.0);}
// direct solution of the l = 2 static equation, floating point: r u' = P/f, r P' = (N-2Nw)P+U u from the hole outwards. +1: no growth, -1: growth, 0: not decided
static int direct(double e,double l){double be=1-e,th=2/((n+1)*be),la=e*l,de=(la-e*e)/(1+th),q=be*be+de,x=2*be-de*th,k1=1-q-la*(n+1.)/N;if(q<=0||k1<=1e-4||la<1e-4)return 0;
  auto f=[&](double r){double s=pow(r,-N);return 1-la*r*r-x*s+q*s*s;};auto rhs=[&](double r,double u,double P,double&du,double&dP){double s=pow(r,-N),w=n*be*s/(1+n*be*s);du=P/(f(r)*r);dP=((N-2*N*w)*P+2*(n+1.)/n*(n-2*N*w)*u)/r;};
  double r=1+1e-7,w=n*be/(1+n*be),P=2*(n+1.)/n*(n-2*N*w)*1e-7,u=1;for(long i=0;i<400000;i++){double F=f(r);if(F<=0)break;double h=.004/N;double fp=(f(r*(1+1e-7))-F)/(r*1e-7);double hz=.02*F/fmax(fabs(fp),1e-9);h=fmin(h,hz);h=fmin(h,.02*(r-1));if(r>1.0001&&F<1e-9)break;if(h<1e-13)break;
    double a1,b1,a2,b2,a3,b3,a4,b4;rhs(r,u,P,a1,b1);rhs(r+h/2,u+h/2*a1,P+h/2*b1,a2,b2);rhs(r+h/2,u+h/2*a2,P+h/2*b2,a3,b3);rhs(r+h,u+h*a3,P+h*b3,a4,b4);u+=h/6*(a1+2*a2+2*a3+a4);P+=h/6*(b1+2*b2+2*b3+b4);r+=h;if(u<=0)return -1;}
  if(f(r)>1e-6)return 0;return P>1e-6?1:P<-1e-6?-1:0;}
static double lrange(double e){double be=1-e,nu=1/(n*be),a0=1/(1+2*nu/(1+1./n)),r=(n+1.)/(n-1);return mn(2,e+be*2*(1-nu)/((1-1./n)*(a0+r)));} // K = 0 there
static int selftest(){long k=0;int bad=0;srand(4);for(int it=0;it<6000;it++){double e=rnd()<.3?pow(10,-4*rnd()):rnd()*(1-1./(n-2)),l=lrange(e)*rnd();Hole o;if(!geom(V(e),V(l),o))continue;double w=rnd()*.9;barrier(o,w,-1);
    double be=1-e,th=2/((n+1)*be),la=e*l,de=(la-e*e)/(1+th),q=be*be+de,x=2*be-de*th,bb=N/(n+1.),m=1./n,y0=1-bb*la,c=y0*(n*x-N*be*(1+la))/(n+1-n*la),k1=1-q-la*(n+1.)/N,cp=y0-c-w*k1;if(la<1e-9||q<=0||k1<=0)continue;
    bool nr=it%2;double v=nr?.5*rnd():0,s=nr?1-v:pow(10,-3.5*rnd())*.5;if(!nr)v=1-s;double r2=pow(s,-2./N),L=la*r2,f=1-L-x*s+q*s*s;if(L>=1||f<1e-3*v)continue;double K=k1/(e*be);Ans a;
    if(nr)a=near(o,V(v),Rt(v),meet(V(e*K/(e*K+v))+V(-1e-15,1e-15),V(0,1)),V(K/(e*K+v))*V(1-1e-15,1+1e-15),SH|SZ|SW);else{V t2=sqr(rootN(s)),LL=o.la/t2,g=o.l/t2;a=far(o,V(s),t2,LL,g/(V(1)+g),SH|SZ|SW);}if(a.out){bad++;continue;}
    if(e>.1){double Z=.05+.6*rnd(),cg=y0-Z,zg=1-bb*L-cg*s;if(zg>1e-2){Hole g=o;barrier0(g,Z);double rf=-2*L+N*x*s-2*N*q*s*s,rz=-2*bb*L+N*cg*s,sg=1+n*be*s,W=((n+1)*(1-(n-2)*be*s)*zg*zg+sg*(rf*zg-f*rz-N*f*zg-2*f)+2*N*n*be*s*f*zg)*m*m/be,nu=m/be;Ans d;double cw,tw;
      if(nr){d=nearsign(g,V(v),Rt(v));cw=W/(zg*zg);tw=1e-8;}else{V t2=sqr(rootN(s)),LL=g.la/t2,qq=g.l/t2;d=far(g,V(s),t2,LL,qq/(V(1)+qq),SW);cw=W/(s*be*be*(nu+s)*(nu+s)*(e+L));tw=1e-10/(s*be*be*(nu+s)*(nu+s)*(e+L));}
      k++;if(!(d.vW.lo()-tw<=cw&&cw<=d.vW.h+tw)){if(bad++<6)printf("W, c'=0, near%d %g [%g,%g]\n",nr,cw,d.vW.lo(),d.vW.h);}}}
    double sg=1+n*be*s,h=1-be*s,ih=mx(1,sqrt(q)/be),wt=nr?be/e:be/(e+L);for(int j=0;j<2;j++){double ze=1-bb*L-c*s-cp*s*s;if(j&&ze<1e-3)continue;double t=j?n*(h-f/ze)/sg:e/(be+m),p=h-sg*t/n,E=p*p/f,g=1/(ih*sg);
      double S2=(g*((n+1.)*(n+1)*(1-p)-N/sg*p*(n+1-n*p)+2*(n+1)*E)-(n+3)*E)*ih/n,SA=pow((1+t)/ih,2)-E;double c2=j?S2*wt*(nr?1:ze/be):S2*wt;V q2=j?a.vs2z:a.vs2h;double tol=1e-9*(1+wt)*(1+E+t*t);k++;if(!(q2.lo()-tol<=c2&&c2<=q2.h+tol)){if(bad++<6)printf("S2 j%d near%d %g [%g,%g]\n",j,nr,c2,q2.lo(),q2.h);}
      if(j){double ca=SA*(nr?be*be/e:ze*ze/(e+L));k++;if(!(a.vsaz.lo()-tol<=ca&&ca<=a.vsaz.h+tol)){if(bad++<6)printf("SA near%d %g [%g,%g]\n",nr,ca,a.vsaz.lo(),a.vsaz.h);}
        double rf=-2*L+N*x*s-2*N*q*s*s,rz=-2*bb*L+N*c*s+2*N*cp*s*s,W=((n+1)*(1-(n-2)*be*s)*ze*ze+sg*(rf*ze-f*rz-N*f*ze-2*f)+2*N*n*be*s*f*ze)*m*m/be,nu=m/be;double cw=nr?W/(be*be*e*(e*K+v)*(e*K+v)):W/(s*be*be*(nu+s)*(nu+s)*(e+L));double tw=nr?1e-11/(be*be*e*(e*K+v)*(e*K+v)):1e-11/(s*be*be*(nu+s)*(nu+s)*(e+L));k++;if(!(a.vW.lo()-tw<=cw&&cw<=a.vW.h+tw)){if(bad++<6)printf("W near%d %g [%g,%g]\n",nr,cw,a.vW.lo(),a.vW.h);}
        if(nr){Ans d=nearsign(o,V(v),Rt(v));if(d.vW.h!=0||d.vW.m!=0){k++;double ct=W/(ze*ze);if(!(d.vW.lo()-1e-7<=ct&&ct<=d.vW.h+1e-7)){if(bad++<6)printf("W sign form %g [%g,%g]\n",ct,d.vW.lo(),d.vW.h);}}}}
      else{double hs=f-v*v*mx(q,be*be);k++;if((a.vsah.lo()>1e-9&&hs<-1e-9)||(a.vsah.h<-1e-9&&hs>1e-9)){if(bad++<6)printf("SA t_h near%d\n",nr);}}}}
  printf("n %d self-test: %ld comparisons, %d failed\n",n,k,bad);return bad||k<5000;}
// interval operations against exact integers of 128 bits
static int rounding(){typedef __int128 Z;long bad=0,wide=0;srand(9);auto big=[](){long k=((long)(rand()&0x3fffffff)<<10)|(rand()&1023);return rand()&1?k:-k;};
  for(int i=0;i<40000;i++){long ka=big(),kb=big(),kc=big()>>20;double w=ldexp(1.0,18);V a((double)mn(ka,kb),(double)mx(ka,kb)),b2((double)kc);Z e1=(Z)ka*kc,e2=(Z)kb*kc;V q=a*b2;Z lo=(Z)q.lo(),hi=(Z)q.h;Z mi=e1<e2?e1:e2,ma=e1<e2?e2:e1;bad+=lo>mi||hi<ma;V p2=V((double)ka)*V((double)kb);Z e=(Z)ka*kb;bad+=(Z)p2.lo()>e||(Z)p2.h<e;wide+=p2.lo()<p2.h;
    V A=V((double)ka)*V(w)*V(w),s1=A+V((double)kb),s2=A-V((double)kb),s3=V((double)kb)-A;Z x=(Z)ka<<36;bad+=(Z)s1.lo()>x+kb||(Z)s1.h<x+kb||(Z)s2.lo()>x-kb||(Z)s2.h<x-kb||(Z)s3.lo()>kb-x||(Z)s3.h<kb-x;V u=sqr(V((double)ka));bad+=(Z)u.lo()>(Z)ka*ka||(Z)u.h<(Z)ka*ka;
    V r=rec(V((double)kb==0?1.0:(double)kb))*V((double)(kb?kb:1));bad+=!(r.lo()<=1&&r.h>=1);}
  printf("n %d interval operations against exact integers: 40000 rounds, wrong %ld, inexact products %ld\n",n,bad,wide);return bad||wide<10000;}
static int control(){int res=rounding();{volatile double a=1,b3=3;V t=rec(V(b3));bool ok=t.lo()<t.h&&t.lo()*3<=1&&(V(a)/V(b3)).h==t.h;printf("n %d rounding upwards active: %d\n",n,ok);if(!ok)res=1;}
  srand(5);int a=0,z=0;for(int i=0;i<40;i++){double e=.02+.3*rnd(),l=lrange(e)*(.3+.6*rnd());V E(e,e+1e-6),Lq(l,l+1e-6);REQ=0;a+=decide(E,Lq)!=0;REQ=3;z+=decide(E,Lq)==2;REQ=0;}printf("n %d closed by one of the rules %d of 40, by S_2 >= 3 lambda (false) %d of 40\n",n,a,z);if(a!=40||z>10)res=1;
  for(int G=0;G<=7;G++){if(G==6)continue;int tr=0,ac=0;long g0=gaps;srand(6);for(int i=0;i<30;i++){double e=G==0?0:.01+.3*rnd(),l=lrange(e)*(.3+.6*rnd());Hole o;if(!geom(V(e,e+1e-7),V(l,l+1e-7),o))continue;barrier(o,.55,-1);if(!range(o,0))continue;tr++;SKIP=G?G:0.5;if(G==0){SKIP=0;Range R=pieces(o,false);if(R.p[0].k!=0){tr--;continue;}SKIP=-1;}ac+=range(o,0);SKIP=0;}
    printf("n %d gap in piece %d: tried %d, accepted %d, reported %ld\n",n,G,tr,ac,gaps-g0);if(tr<5||ac)res=1;}
  {int un=0,st=0,wr=0,b1=0,b2=0;srand(8);for(int i=0;i<160;i++){double e=.3+(.69-1./(n-2))*rnd(),l=lrange(e)*pow(rnd(),.3);if(l<=0)continue;int d=direct(e,l);if(!d)continue;(d>0?st:un)++;Hole o;if(!geom(V(e),V(l),o))continue;bool x=false,y=false;for(double f:{.5,.2,.8,0.}){barrier(o,0,f);x=x||(o.z1.lo()>0&&range(o,1));}for(double Z:{.1,.3,.04,.7}){barrier0(o,Z);x=x||range(o,1);y=y||range(o,2);}for(double w:{1.4,.9,2.5}){barrier(o,w,-1);y=y||(o.z1.lo()>0&&range(o,2));}b1+=x;b2+=y;if((x&&d>0)||(y&&d<0)||(x&&y))wr++;}
    printf("n %d direct solution: l = 2 grows at %d holes, not at %d; W <= 0 everywhere at %d, W >= 0 everywhere at %d, against the direct solution %d\n",n,un,st,b1,b2,wr);if(wr||un+st<60||b1+b2<5||(n<9&&b2==0))res=1;}
  {long c=0,o=0;HB q={.3,.31,.4,.45,1};bool x=root(q,3000,c,o),y=root(q,3000,c,o,1);printf("n %d one box of holes dropped: complete %d, with the drop %d\n",n,x,y);if(!x||y)res=1;}
  gaps=0;printf("RESULT control n %d %s\n",n,res?"FAILED":"OK");return res;}
int main(int c,char**v){std::fesetround(FE_UPWARD);if(c<3)return 2;setn(atoi(v[1]));clearR();string md=v[2];if(md=="test")return selftest();if(md=="control")return control();
  if(md=="cover"||md=="one"){const int NE=48,NL=40;double e1=1-1./(n-2)+1e-12,Eg[NE+1],Lg[NL+1];for(int i=0;i<=NE;i++)Eg[i]=i==NE?e1:e1*i/NE;for(int i=0;i<=NL;i++)Lg[i]=2.*i/NL;if(!((V(Eg[NE])+rec(V(n-2))).lo()>=1&&Eg[0]==0&&Lg[0]==0&&Lg[NL]==2)){puts("RESULT parameter range wrong");return 1;}
    int i=atoi(v[3]),m=atoi(v[4]);long closed=0,open=0,part=0,k=0;for(int a=0;a<NE*NL;a++)if(md=="one"?(a/NL==i&&a%NL==m):a%m==i){k++;if(!root({Eg[a/NL],Eg[a/NL+1],Lg[a%NL],Lg[a%NL+1],1},c>5?atol(v[5]):2000000000L,closed,open))if(part++<12)printf("  root %d %d (e %.4f l %.4f) not complete\n",a/NL,a%NL,Eg[a/NL],Lg[a%NL]);}
    bool ok=!open&&!part&&!gaps&&k>0;printf("RESULT second program n %d share %s of %s roots %ld closed %ld (no hole %ld, S %ld, W<=0 %ld, W>=0 %ld) open %ld incomplete roots %ld gaps %ld cells %ld %s\n",n,v[3],v[4],k,closed,cnt[1],cnt[2],cnt[3],cnt[4],open,part,gaps,ncell,ok?"CLOSED":"NOT CLOSED");return ok?0:1;}
  return 2;}
