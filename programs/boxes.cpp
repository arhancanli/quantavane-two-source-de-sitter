// Sign conditions for explicit functions of three parameters and one position variable, tested on boxes. Formulas: README.md.
// Interval arithmetic in round-to-nearest: every result is moved by one unit in the last place only if the exact rounding error (two-sum, fma) has the wrong sign.
// usage: boxes points k seed | boxes sample k seed | boxes control | boxes cover c i m | boxes one c i m limit ; exit code 1 if something fails or stays open
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
using std::vector;using std::min;using std::max;
static const double INF=HUGE_VAL;
static inline bool fin(double x){return std::fabs(x)<=1.79e308;}
static inline double nb(double x){if(!fin(x))return -INF;if(x==0)return -4.9406564584124654e-324;int64_t i;memcpy(&i,&x,8);i+=x>0?-1:1;memcpy(&x,&i,8);return x;} // next number below
static inline double na(double x){return -nb(-x);}
static inline double addl(double a,double b){double s=a+b;if(!fin(s))return -INF;double t=s-a,r=(a-(s-t))+(b-t);return r<0?nb(s):s;}
static inline double addh(double a,double b){return -addl(-a,-b);}
static inline double mull(double a,double b){if(a==0||b==0)return 0;double p=a*b;if(!fin(p))return p>0&&p==p?1.7e308:-INF;if(std::fabs(p)<1e-270)return nb(nb(p));return std::fma(a,b,-p)<0?nb(p):p;}
static inline double mulh(double a,double b){return -mull(-a,b);}
struct I{double l,h;I():l(0),h(0){}I(double a):l(a),h(a){}I(double a,double b):l(a),h(b){}};
static inline I operator+(const I&a,const I&b){return I(addl(a.l,b.l),addh(a.h,b.h));}
static inline I operator-(const I&a){return I(-a.h,-a.l);}
static inline I operator-(const I&a,const I&b){return I(addl(a.l,-b.h),addh(a.h,-b.l));}
static inline I operator*(const I&a,const I&b){
  if(a.l>=0){if(b.l>=0)return I(mull(a.l,b.l),mulh(a.h,b.h));if(b.h<=0)return I(mull(a.h,b.l),mulh(a.l,b.h));return I(mull(a.h,b.l),mulh(a.h,b.h));}
  if(a.h<=0){if(b.l>=0)return I(mull(a.l,b.h),mulh(a.h,b.l));if(b.h<=0)return I(mull(a.h,b.h),mulh(a.l,b.l));return I(mull(a.l,b.h),mulh(a.l,b.l));}
  if(b.l>=0)return I(mull(a.l,b.h),mulh(a.h,b.h));if(b.h<=0)return I(mull(a.h,b.l),mulh(a.l,b.l));
  return I(min(mull(a.l,b.h),mull(a.h,b.l)),max(mulh(a.l,b.l),mulh(a.h,b.h)));}
static inline double recl(double x){if(!fin(x))return 0;double r=1/x,e=std::fma(r,x,-1.0);return (x>0?e>0:e<0)?nb(r):r;} // below 1/x; an infinite end stands for "no bound"
static inline double rech(double x){double r=1/x,e=std::fma(r,x,-1.0);return (x>0?e<0:e>0)?na(r):r;}
static inline I rec(const I&a){if(a.l>0||a.h<0)return I(recl(a.h),rech(a.l));if(a.l==0&&a.h>0)return I(recl(a.h),INF);return I(-INF,INF);} // second case: the true value is > 0
static inline I operator/(const I&a,const I&b){return a*rec(b);}
static inline I sq(const I&a){if(a.l>=0)return I(mull(a.l,a.l),mulh(a.h,a.h));if(a.h<=0)return I(mull(a.h,a.h),mulh(a.l,a.l));return I(0,max(mulh(a.l,a.l),mulh(a.h,a.h)));}
static inline I pos(const I&a){return I(max(a.l,0.0),max(a.h,0.0));}
static inline I meet(const I&a,const I&b){return I(max(a.l,b.l),min(a.h,b.h));}
static I root(const I&a){double l=max(a.l,0.0),h=max(a.h,0.0),r=std::sqrt(l),s=std::sqrt(h);if(fin(l)&&std::fma(r,r,-l)>0)r=nb(r);if(!fin(h))s=INF;else if(std::fma(s,s,-h)<0)s=na(s);return I(max(r,0.0),s);}
static I RC[80];
// ---------- exponential function, phi1(x) = (e^x-1)/x, phi2(x) = (phi1(x)-1)/x, logarithm; all with proved remainders
static I expo(double x){if(x==0)return I(1);if(x<0)return rec(expo(-x));if(x>700)return I(1e300,INF);int k=0;double y=x;while(y>0.03125){y*=.5;k++;}I Y(y),S(1);for(int j=9;j>=1;j--)S=I(1)+Y*S*RC[j];S.h=addh(S.h,1e-21);while(k--)S=sq(S);return S;} // rest y^10/10! (1+y+...) < 1e-21
static I ph1(double x){if(x>600)return I(1e200,INF);if(x>.5)return (expo(x)-I(1))/I(x);I X(x),S(1);for(int j=14;j>=1;j--)S=I(1)+X*S*RC[j+1];S.h=addh(S.h,1e-17);return S;} // rest 2 x^15/16! < 1e-17
static I ph2(double x){I X(x),S(1);for(int j=13;j>=1;j--)S=I(1)+X*S*RC[j+2];S=S*I(.5);S.h=addh(S.h,1e-17);return S;} // x <= 1/2, rest 2 x^14/16! < 1e-17
static inline I Phi1(const I&x){return I(ph1(max(x.l,0.0)).l,ph1(max(x.h,0.0)).h);}
static I Ln(double x){double y=std::log(x),d=1e-15*(1+std::fabs(y));for(int i=0;i<60;i++){double a=y-d,b=y+d;if(expo(a).h<=x&&expo(b).l>=x)return I(a,b);d*=4;}return I(-INF,INF);} // the library value is only a guess
static double PK[4096];static I PV[4096];
static I P2(double v){uint64_t q;memcpy(&q,&v,8);unsigned i=(unsigned)((q*0x9E3779B97F4A7C15ull)>>52);if(PK[i]!=v){I X(v),S(0);for(int j=54;j>=0;j--)S=RC[j+2]+X*S;S.h=addh(S.h,1e-17);PV[i]=S;PK[i]=v;}return PV[i];} // (-ln(1-v)-v)/v^2 = sum v^j/(j+2), v <= 1/2
static I Rend(double v,double z){I p=P2(v),yv=I(1)+I(v)*p,x=I(z)*I(v)*yv;return p*Phi1(x)+I(z)*yv*I(ph2(max(x.l,0.0)).l,ph2(x.h).h);} // ((1-v)^-z - 1 - z v)/(z v^2); grows with v and with z
// ---------- constants of the subdivision
static int NMIN=15;static double MU0=1;static const double MA=0.97,S1=0.03125,L1=0.0625,V0=0.046875;static double RMA=0;
// ---------- one box: chart 1 (be, ga, nu), chart 2 (G, j, nu) with G = be ga, j = 1/ga
struct Par{int ch;I be,e,nu,mu,ga,G,j,th,eta,z,K,l,la,a,Q,qh,xh,D,yD,y0,c,cc,c1,zt,B0,b,gp,rt,i0,ip,g1,gr,th1,p1,p3,p4,m1,m2,cp,ep,ca,cb;double w;};
static bool setpar(int ch,I u,I v,I w,Par&o){I E(1);o.ch=ch;I nu=w,be,ga,G;
  if(ch==1){be=u;ga=v;if(be.l>0){nu.h=min(nu.h,(I(MU0)/I(be.l)).h);ga.h=min(ga.h,((E-I(nu.l))/(E+I(nu.l))/I(be.l)).h);}nu.h=min(nu.h,rec(E+I(2)*I(be.l)).h);if(nu.l>0)be.h=min(be.h,(I(MU0)/I(nu.l)).h);if(nu.l>nu.h||be.l>be.h||ga.l>ga.h)return false;G=be*ga;}
  else{G=u;o.j=v;G.h=min(G.h,((E-I(nu.l))/(E+I(nu.l))).h);if(G.l>G.h)return false;be=G*o.j;nu.h=min(nu.h,rec(E+I(2)*I(be.l)).h);if(nu.l>nu.h)return false;}
  o.be=be;o.ga=ga;o.nu=nu;o.G=G;I e=E-be;o.e=e;I mu=meet(be*nu,I(0,MU0));if(mu.l>mu.h)return false;o.mu=mu;
  o.p1=E+mu;o.p3=E+I(3)*mu;o.p4=I(E+I(4)*I(mu.l)-sq(I(mu.l))).l;o.p4=I(o.p4.l,(E+I(4)*I(mu.h)-sq(I(mu.h))).h);o.m1=E-mu;o.m2=E-I(2)*mu;o.b=I(((E-I(mu.h))/(E+I(mu.h))).l,((E-I(mu.l))/(E+I(mu.l))).h);
  o.th=I(2)*nu/o.p1;o.eta=I(2)*nu/o.m1;o.z=I((I(2)*I(mu.l)/(E-I(mu.l))).l,(I(2)*I(mu.h)/(E-I(mu.h))).h);
  I kap=E-nu-G*(E+nu);if(kap.h<0)return false;o.K=I(2)*pos(kap)/o.m1;I gt=G*(E+o.th);
  I l=meet(e+be*gt,E-be*(E-gt));if(l.h<=0)return false;l=pos(l);o.l=l;I la=e*l;o.la=la;I a=E+e*(E-gt);if(be.l>.2)a=meet(a,(E-la)/be);if(a.h<=0)return false;a=pos(a);o.a=a;
  o.qh=be+e*G;if(ch==1){o.Q=E+e*ga;if(o.Q.h<=0)return false;o.Q=pos(o.Q);o.qh=meet(o.qh,be*o.Q);}if(o.qh.h<=0)return false;o.qh=pos(o.qh);
  o.xh=I(2)-o.th*e*G;o.D=a+nu;I nl=nu*la/o.D;o.yD=(E+nl)/o.p1;o.y0=(o.D+nu*la)/o.p1;o.zt=o.y0+o.yD*(o.th*G-mu*l);o.c1=E-gt+o.th*l-o.zt;
  I c0=I(2)*nu+o.m1*a;o.ca=o.yD*c0;o.cb=-(o.yD*o.th*e);o.c=meet(o.yD*(be*c0-o.th*e*G),E+e*o.c1);if(ch==1){o.cc=o.yD*(c0-o.th*e*ga);o.c=meet(o.c,be*o.cc);}
  o.B0=I(2)*o.b-E-nl;if(ch==1)o.B0=o.B0+o.th*e*ga/o.D;else o.B0.h=INF;
  o.th1=o.p1/(E+nu);if(ch==1){o.gp=pos(ga);o.rt=root(E+e*o.gp);o.i0=o.gp/(E+o.rt);o.ip=o.rt-E;o.g1=rec(E+e*o.gp);o.gr=o.gp*o.g1;}return true;}
static void setw(Par&o,double w){o.w=w;o.cp=o.zt-I(w)*o.K;o.ep=o.e*o.cp;}
// ---------- one cell of positions
struct Cell{I s,m0,m1,r,L,A,H,ph,Lr,LrW;double Nr;}; // r = m1/m0 = s/nu, Lr = (L-la)/be, LrW = Lr/(e+L), Nr <= Lr/(nu(e+L))
struct Ev{bool out=false,th=false,bar=false,neg=false;I t[10];};
static const int TH=1,BAR=2,NEG=4,TWO=8;static bool TEST=false;static double WRONG=0;
static bool vertex(const Par&o,const I&T,const I&s,const I&m0,const I&m1,const I&A1,const I&co,const I&p,I*t){if(!TEST&&(co-o.p3*o.ip).h<=0)return true;I q=T*A1+o.nu*o.m1*sq(T)-o.be*co+p*(I(2)*o.be*sq(m0)+o.m1*m0*T+pos(o.p4*m1*rec(I(2)*(o.nu+s))));if(t)*t=q;return (co-o.p3*o.ip).h<=0||q.l>=0;}
static void far(const Par&o,const Cell&c,int ask,Ev&r){I E(1);const I&s=c.s,&m0=c.m0,&m1=c.m1,&A=c.A,&H=c.H,&L=c.L,&e=o.e,&be=o.be,&nu=o.nu,&mu=o.mu;I ph=c.ph,xq=o.xh*s-o.qh*sq(s),f=ph-xq;if(f.h<0){r.out=true;return;}f=pos(f);ph.l=max(ph.l,xq.l);if(ph.l>ph.h){r.out=true;return;}
  I ns=nu+s,co=I(2)*o.p1*m0-o.p3,A1=o.p4*m1+I(4)*mu*m0,v=E-s,h=e+be*v,n1=E+nu,WT=e+L;
  if(ask&TH){I T=e/n1,pp=o.th1*v,hp=h+pp,p2=sq(pp);
    I g=m1*(o.p4*f/n1-co*ns*(be*o.G*(o.th+s)+hp/n1))+nu*(f*(I(4)*be*m0+o.m1*T)-co*hp)/n1;
    I P1=f*H/n1*(A1+nu*o.m1*T)+co*(A-H*(be*o.G*s*(o.th+s)+ns*hp/n1))-o.p3*o.i0*H*p2,P2_=A*co-o.p3*o.i0*H*p2+H*g;
    double lo=INF;if(o.ga.h>=0){I gp=pos(o.ga);lo=(e*co+gp*(sq(be)*(E+o.th)*co-o.p3*p2/(E+root(E+e*gp)))).l;}if(o.ga.l<0)lo=min(lo,(o.l*co).l);
    I P3=be*c.LrW*co+H*(I(lo)+g);double best=max(max(P1.l,P2_.l),P3.l);if(TEST){r.t[0]=meet(P1,P2_);r.t[1]=I(P3.l,INF);}
    I u=H*v*o.K-c.LrW+H*o.l*o.eta*v,u2=u+H*sq(v)*o.G,d1=f-sq(v)*o.qh,d2=f-sq(v)*be;if(TEST){r.t[2]=meet(u,d1/WT);r.t[3]=meet(u2,d2/WT);}
    bool ok=best>=WRONG&&(u.l>=0||d1.l>=0)&&(u2.l>=0||d2.l>=0);if(ok||TEST)r.th=vertex(o,T,s,m0,m1,A1,co,pp,TEST?&r.t[4]:0)&&ok;}
  if(!(ask&(BAR|NEG|TWO)))return;bool two=ask&TWO;I cp=two?I(0):o.cp,ep=two?I(0):o.ep,cs=o.c+ep*s,D3=o.xh-o.qh*s-cs,y=ph+o.th*L,U=meet(y-s*cs,f+o.th*L+s*D3);if(!(U.l>0||D3.l>0))return;U=pos(U); // s > 0, f >= 0: the true value of U is > 0
  if(ask&BAR){I in=-(o.G*(o.th+s))-(o.c1+cp*s)*h,Nn=m0*A*I(2)/o.p1+m1*(o.b*A+H*in),TU=WT*Nn,L2=I(2)*L/o.p1,X0=TU*A1-be*co*U,cf=X0+co-o.p3*o.ip,cn=L2*X0+o.m1*sq(TU),cs3=D3*X0;
    I N1=f*cf+nu*cn+s*cs3,N2=f*cf+nu*(cn+c.r*cs3),br=U*(A*o.b+H*be*s*(o.c1+cp*s))-o.th*A-s*(o.b*A+H*in),N3=U*Nn*A1+nu*o.m1*WT*sq(Nn)+co*br-o.p3*o.i0*H*f;
    I M1=o.g1*sq(be*U+TU)-be*f,M2=o.g1*(I(2)*be*U*Nn+WT*sq(Nn))-be*br-sq(be*U)*H*o.gr;I ad=f*(X0+I(2)*be*sq(m0)*U+o.m1*m0*TU+pos(o.p4*m1*U*rec(I(2)*ns))),vv=ad+nu*cn+s*cs3,vv2=ad+nu*(cn+c.r*cs3);
    if(TEST){r.t[5]=meet(N1,N2);r.t[6]=N3;r.t[7]=M1;r.t[8]=M2;r.t[9]=meet(vv,vv2);}
    r.bar=(N1.l>=WRONG||N2.l>=WRONG||N3.l>=WRONG)&&(M1.l>=0||M2.l>=0)&&(TU.l>=0||(be*U+TU).l>0)&&((co-o.p3*o.ip).h<=0||vv.l>=0||vv2.l>=0);}
  if(ask&(NEG|TWO)){I bp=o.b*o.m1*ph,B=bp+nu*o.B0;double t=-INF;if(B.l>=0)t=mull(c.Nr,B.l);if(bp.l>=0)t=max(t,addl(mull(c.Nr,bp.l),(c.LrW*I(o.B0.l)).l));if(!(t>=0))return;double lead=mull(mull(2,mull(max(m0.l,0.0),max(m0.l,0.0))),t); // lead <= 2 m0^2 (Lr/(nu(e+L))) B, and B >= 0
    I b1=o.p1*o.c-o.m1*o.xh+I(2)*(I(3)-I(2)*mu)*L-I(4)*mu,b3=I(2)*nu*o.m1*o.qh+o.m1*o.xh-o.p1*o.m2*o.c,t3=I(3)-mu;double lw=mull(lead,max(WT.l,0.0));
    if(two){I X=m1*(m0*(o.ca*b1+y*(I(2)*o.xh-t3))+m1*(o.ca*b3-o.p1*y))-I(lw),Y=m1*(m0*(o.cb*b1-t3*e*y)+m1*(o.cb*b3-o.p1*e*y)),V=o.ch==1?X+o.ga*Y:o.j*X+Y;r.neg=V.h<=0||(o.ch==1?o.ga.l>=0&&X.h<=0&&Y.h<=0:X.h<=0&&Y.h<=0);if(TEST)r.t[0]=I(-INF,V.h);return;}
    I Zn=I(2)*nu*o.p1*o.c+nu*(I(6)-I(8)*mu),q5=E+I(5)*mu-I(4)*sq(mu),w4=nu*(o.p1*ep+o.m1*o.qh)+I(2)*o.m1*o.xh-I(2)*o.p1*o.m2*o.c,w5=-(o.p1*o.m2*ep+o.m1*o.qh),ww=w4+s*w5,Z3=Zn-q5*ph;
    I X=m1*(m0*(o.cc*b1+y*(I(2)*o.xh-t3*o.Q))+m1*(o.cc*b3-o.p1*o.Q*y))-I(lw),Z=m1*(m1*(Z3+s*ww)-m0*(I(2)*nu+t3*ph)),V=be*X+ep*Z;bool zn=Z.h<=0||(ph.l>=0&&(m1*(I(2)*o.p1*o.c+I(6)-I(8)*mu+c.r*ww)-I(2)*m0).h<=0);
    r.neg=V.h<=-WRONG||(X.h<=0&&zn&&ep.l>=0&&WRONG==0);if(TEST){r.t[0]=I(-INF,V.h);r.t[1]=I(-INF,INF);}
    if((!r.neg||TEST)&&be.l>=.25){I x1=-(o.th*o.G),q1=o.G-E,W2=o.c1*b1+o.p1*o.c1-o.m1*x1+y*(I(2)*(x1-o.xh)-t3*q1)+o.p1/be-cp*(I(2)*nu+t3*ph),L2=I(2)*(I(3)-I(2)*mu)-o.m1/be,
        W3=o.c1*b3+I(2)*o.m1*nu*o.G+o.m1*x1-o.p1*o.m2*o.c1-o.p1*(q1*y+rec(be))+cp*(Z3+s*ww),L3=o.m1/be,V2=m1*(m0*(H*W2+A*L2)+m1*(H*W3+A*L3))-I(mull(be.l,lead));if(V2.h<=-WRONG)r.neg=true;if(TEST)r.t[1]=I(-INF,V2.h);}}}
// near s = 1: v = 1-s in [0,1/2], sg = v/(K+v), R = K+v; every form is divided by a positive power of R
static void near(const Par&o,I v,I sg,int ask,Ev&r){I E(1);const I&e=o.e,&be=o.be,&nu=o.nu,&mu=o.mu;I sm=pos(E-sg),R=I(Rend(v.l,o.z.l).l,Rend(v.h,o.z.h).h),er=o.eta*R,F=meet(o.qh-o.la*er,be+e*(o.G-o.l*er)),Fs=o.G-o.l*er,fr=e*sm+sg*F;if(fr.h<0){r.out=true;return;}fr=pos(fr);
  I s=E-v,ns=nu+s,m0((I(nu.l)/(I(nu.l)+I(s.h))).l,(I(nu.h)/(I(nu.h)+I(s.l))).h),m1=pos(E-m0),co=I(2)*o.p1*m0-o.p3,A1=o.p4*m1+I(4)*mu*m0,n1=E+nu;
  if(ask&TH){I A2=A1/n1+nu*o.m1*e/sq(n1),C1=e*A2-be*co,C2=F*A2+co*((o.th1+be)/n1-be*Fs)-o.p3*o.i0*sq(o.th1),q=sm*C1+sg*C2,u=sm-sg*o.l*er,u2=sm+sg*Fs;if(TEST){r.t[0]=q;r.t[2]=u;r.t[3]=u2;}
    bool ok=q.l>=WRONG&&u.l>=0&&u2.l>=0;if(ok||TEST)r.th=vertex(o,e/n1,s,m0,m1,A1,co,o.th1*v,TEST?&r.t[4]:0)&&ok;}
  if(!(ask&(BAR|NEG)))return;I w(o.w),r1=E+v*R,bl=o.b*o.l*o.eta*r1,zs=o.c1+o.cp*(I(2)-v)-bl,z2=E+e*zs,Z=e*w*sm+sg*z2;if(!(Z.l>0||(o.w>0&&z2.l>0)))return;Z=pos(Z); // e, K, v > 0: the true value is > 0
  if(ask&BAR){I P=Z+sg*o.K*(be*w-E)+sg*v*(be*zs-Fs),Pn=P/ns,Ns=sm*(E-I(2)*be*w*z2)+sg*(Fs-be*zs*(I(2)+e*zs)),xs=z2*Pn*A1+co*Ns-o.p3*o.i0*fr,xe=w*Pn*A1-co*be*sq(w)*sm,q1=nu*o.m1*e*sq(Pn),N=sg*xs+e*sm*xe+q1;
    I bg=be*be*o.gr,ys=I(2)*be*o.g1*z2*Pn-be*Ns-bg*z2*Z,ye=I(2)*be*o.g1*w*Pn+sq(be*w)*sm-bg*w*Z,M=sg*ys+e*sm*ye+o.g1*e*sq(Pn);
    I vv=A1*e*Pn*Z+q1*e-be*co*sq(Z)+(o.K+v)*sg*fr*(I(2)*be*sq(m0)*Z+o.m1*m0*e*Pn+o.p4*m1*Z/(I(2)*ns));if(TEST){r.t[5]=N;r.t[7]=M;r.t[9]=vv;}
    r.bar=N.l>=WRONG&&M.l>=0&&(P.l>=0||(be*Z+e*Pn).l>0)&&((co-o.p3*o.ip).h<=0||vv.l>=0);}
  if(ask&NEG){I k=o.p1*(nu-o.m2*s),kk=o.m1*(s-nu),J=o.m1*(I(4)*o.qh-o.xh-I(2)*o.qh*v)-I(2)*mu*o.la*o.eta*r1,Lm=o.l*(E+be*v*o.eta*r1),Hz=o.m1*s*(o.c+I(2)*o.ep*s)+I(2)*nu*(E-o.b*e*Lm),Fo=Fs-E;
    I Js=o.m1*((I(4)-I(2)*v)*(o.G-E)+o.th*o.G)-I(2)*mu*o.l*o.eta*r1,Hs=o.m1*s*(o.c1+I(2)*o.cp*s)-I(2)*nu*o.b*Lm,Cz=k*zs*(E+z2)+kk*v*(Fo*z2+zs)+ns*(J*zs+Js-Fo*Hz-Hs)-I(2)*nu*(nu+mu*s);if(e.l>.25)Cz=meet(Cz,(k*sq(z2)+kk*v*F*z2+ns*(J*z2-F*Hz))/e);
    I Pw=w*(k*w+kk*v+ns*o.m1),Rw=I(2)*k*w*z2+kk*v*(z2+w*F)+ns*(o.m1*z2+w*J-Hz),V=e*sq(sm)*Pw+sg*sm*Rw+sq(sg)*Cz;if(e.l>.25){I sf=sg*fr,rf=o.m1*fr+sg*(J-o.m1*F);V=meet(V,(k*sq(Z)+kk*v*fr*Z+ns*(rf*Z-sf*Hz))/e);}r.neg=V.h<=-WRONG;if(TEST)r.t[1]=V;}}
// ---------- cells. kinds from the outer end inwards: 0 u = eta ln(1/s) from its largest value to 0; 1 L from 1 to L1; 2 A from 1 to 0 with L <= L1 (0, or 1 and 2: s <= nu(1-MA)/MA);
//            3 m0 from MA down, s <= S1; 4 s from S1 up; 5 v from 1/2 down to V0; 6 sg down to 0, v <= V0
static bool fromu(const Par&o,const I&u,double Yl,Cell&c){I E(1),x=o.be*u,P=Phi1(x),X=E+x*P,Lr=pos(o.la*u*P);if(Lr.l>o.a.h)return false;Lr.h=min(Lr.h,o.a.h);c.Lr=Lr;c.ph=pos(o.a-Lr);c.L=meet(meet(o.la*X,E-o.be*c.ph),I(0,1));if(c.L.l>c.L.h)return false;
  I q=pos(o.l*X);c.H=I(recl(addh(1,q.h)),rech(addl(1,q.l)));c.A=pos(I(addl(1,-c.H.h),addh(1,-c.H.l)));c.LrW=meet(pos(o.l*c.H*u*P),Lr*rec(o.e+c.L));if(c.LrW.l>c.LrW.h)return false;c.Nr=max(0.0,(I((o.l*c.H).l)*I(2)/I(o.m1.h)*I(max(Yl,0.0))*I(max(P.l,1.0))).l);if(o.nu.h>0)c.Nr=max(c.Nr,(I(c.LrW.l)/I(o.nu.h)).l);return true;}
static double lnup(double x){return -Ln(x).l;}static double lnlo(double x){return -Ln(x).h;} // bounds of ln(1/x)
static bool tail(const Par&o,double ul,Cell&c){I E(1);double nl=max(o.nu.l,0.0),nh=o.nu.h,rh=RMA,k=(I(o.m1.l)*I(max(ul,0.0))/I(2)).l;if(k>0&&nh>0){double x=min(max(k,nl),nh);rh=min(rh,(rec(expo(min((I(k)/I(x)).l,700.0)))/I(x)).h);} // s/nu = exp(-k'/nu)/nu, k' >= k, largest at nu = k
  c.r=I(0,rh);c.m1=I(0,(I(rh)/(E+I(rh))).h);c.m0=E-c.m1;double sh=min(1.0,(I(nh)*I(rh)).h);c.s=I(0,sh);double Y=max(0.0,sh>0?lnlo(sh):0);if(nh>0&&k>0)Y=max(Y,(I(k)/I(nh)).l);c.Nr=Y;return true;}
static double umin(const Par&o){double nl=o.nu.l;if(!(nl>0))return 0;return (I(2)/I(o.m1.h)*I(nl)*I(max(0.0,lnlo((I(nl)*I(RMA)).h)))).l;} // u >= (2/(1-mu)) nu ln(1/(nu RMA)), which grows with nu
static bool cell(const Par&o,int k,double lo,double hi,Cell&c){I E(1);double nl=max(o.nu.l,0.0),nh=o.nu.h;
  if(k==4){c.s=I(lo,hi);I Y(max(0.0,lnlo(hi)),lnup(lo));if(hi==1)Y.l=0;c.m0=I((I(nl)/(I(nl)+I(hi))).l,(I(nh)/(I(nh)+I(lo))).h);c.m1=pos(E-c.m0);c.r=I((I(lo)/I(nh)).l,nl>0?(I(hi)/I(nl)).h:INF);return fromu(o,o.eta*Y,Y.l,c);}
  if(k==3){double rl=((E-I(hi))/I(hi)).l,rh=lo>0?((E-I(lo))/I(lo)).h:INF;double sl=mull(nl,rl),sh=S1;if(fin(rh))sh=min(sh,mulh(nh,rh));if(sl>sh)return false;c.m0=I(lo,hi);c.m1=E-c.m0;c.r=I(rl,rh);c.s=I(sl,sh);
    double a=0;if(nl>0){double x=fin(rh)?min(mulh(nl,rh),S1):S1;a=mull(nl,max(0.0,lnlo(x)));}double n2=min(nh,(I(S1)/I(rl)).h),x2=mull(n2,rl);double bb=x2>0?mulh(n2,max(0.0,lnup(min(x2,S1)))):0;if(a>bb)return false; // nu ln(1/s) with s = nu r <= S1 < 1/e: grows with nu, falls with r
    return fromu(o,I(2)/o.m1*I(a,bb),max(0.0,lnlo(sh)),c);}
  if(k==0){if(hi<umin(o))return false;Cell d;tail(o,lo,d);c=d;return fromu(o,I(lo,hi),d.Nr,c);}
  if(k==1){if(o.la.l>hi)return false;c.L=I(max(lo,o.la.l),hi);c.A=I((I(c.L.l)/(I(c.L.l)+I(o.e.h))).l,(I(hi)/(I(hi)+I(o.e.l))).h);}
  else{double al=(I(o.l.l)/(E+I(o.l.l))).l;if(al>hi)return false;c.A=I(max(lo,al),hi);c.L=I(max(0.0,o.la.l),L1);if(hi<1)c.L.h=min(c.L.h,(I(o.e.h)*I(hi)/(E-I(hi))).h);c.L.l=max(c.L.l,(I(o.e.l)*I(lo)).l);if(c.L.l>c.L.h)return false;}
  c.H=pos(E-c.A);c.ph=pos((E-c.L)/o.be);c.Lr=(c.L-o.la)/o.be;if(c.Lr.h<0)return false;c.Lr=pos(c.Lr);c.LrW=(c.A-o.l*c.H)/o.be;if(c.LrW.h<0)return false;c.LrW=meet(pos(c.LrW),c.Lr*rec(o.e+c.L));if(c.LrW.l>c.LrW.h)return false;
  double ul=c.L.h>0?(I(c.Lr.l)/I(c.L.h)).l:0,q=o.la.h>0?(I(c.L.l)/I(o.la.h)).l:1;if(c.H.h>0&&o.l.h>0)q=max(q,(I(c.A.l)/(I(c.H.h)*I(o.l.h))).l);if(q>1)ul=max(ul,(I(-lnup(min(q,1e200)))/I(o.be.h)).l); // u >= Lr/L and u = ln(L/la)/be
  ul=max(ul,umin(o));Cell d;tail(o,ul,d);c.r=d.r;c.m0=d.m0;c.m1=d.m1;c.s=d.s;c.Nr=(I((pos(o.l*c.H)).l)*I(2)/I(o.m1.h)*I(d.Nr)).l;if(nh>0)c.Nr=max(c.Nr,(I(c.LrW.l)/I(nh)).l);c.Nr=max(c.Nr,0.0);return true;}
static long ncell=0;static bool DBG=false;
static void eval(const Par&o,int k,double lo,double hi,int ask,Ev&r){ncell++;if(k<=4){Cell c;if(!cell(o,k,lo,hi,c)){r.out=true;return;}far(o,c,ask,r);return;}
  I v,g;if(k==5){v=I(lo,hi);g=I((I(lo)/(I(o.K.h)+I(lo))).l,(I(hi)/(I(o.K.l)+I(hi))).h);}else{g=I(lo,hi);v=I((I(o.K.l)*I(lo)/(I(1)-I(lo))).l,V0);if(hi<1)v.h=min(V0,(I(o.K.h)*I(hi)/(I(1)-I(hi))).h);if(v.l>v.h){r.out=true;return;}}near(o,v,g,ask,r);}
struct Piece{int k;double a,b;};struct Rec{int k;double a,b;};static vector<Rec> done;static int SKIP=-1;static bool skipped=false;
static vector<Piece> pieces(const Par&o,bool two){vector<Piece> p;if(o.la.l>=.1)p.push_back({0,(I(o.a.h)/I(o.la.l)).h,0});else{p.push_back({1,1,L1});p.push_back({2,1,0});}double nl=max(o.nu.l,0.0);p.push_back({3,MA,min(MA,max(0.0,(I(nl)/(I(nl)+I(S1))).l))});p.push_back({4,S1,two?1:.5});
  if(!two){p.push_back({5,.5,V0});p.push_back({6,(I(V0)/(I(o.K.l)+I(V0))).h,0});}return p;}
static bool complete(const vector<Piece>&p){size_t i=0;for(auto&q:p){double x=q.a;while(i<done.size()&&done[i].k==q.k){if(done[i].a!=x)return false;x=done[i].b;i++;}if(x!=q.b)return false;}return i==done.size();}
static bool walk(const Par&o,int k,double a,double b,int dep,int mode,bool&flag){double lo=min(a,b),hi=max(a,b);Ev r;bool ok; // mode 0: th alone, 1: neg and (th or bar) until neg is lost, then th, 2: growth
  if(mode==2){eval(o,k,lo,hi,TWO,r);ok=r.out||r.neg;}
  else if(!flag){eval(o,k,lo,hi,TH,r);ok=r.out||r.th;}
  else{eval(o,k,lo,hi,TH|BAR|NEG,r);ok=r.out||(r.neg&&(r.th||r.bar));if(!ok&&dep==0&&!r.neg){flag=false;ok=r.th;if(!ok)dep=3;}}
  if(ok){if(SKIP==k&&!skipped){skipped=true;return true;}done.push_back({k,a,b});return true;}
  if(dep==0&&DBG){Ev x;TEST=true;eval(o,k,lo,hi,mode==2?TWO:TH|BAR,x);Ev y;if(mode!=2)eval(o,k,lo,hi,NEG,y);TEST=false;printf("   mode %d w %g flag %d kind %d [%.9g %.9g] th %d bar %d neg %d",mode,o.w,flag,k,lo,hi,x.th,x.bar,y.neg);for(int i=0;i<10;i++)printf(" %d[%.3g %.3g]",i,x.t[i].l,x.t[i].h);printf(" W<= %.3g %.3g\n",y.t[0].h,y.t[1].h);}
  if(dep==0)return false;double m=(k==1||k==4||k==5)&&lo>0&&hi>4*lo?std::sqrt(lo*hi):.5*(a+b);if(!(m>lo&&m<hi))return false;return walk(o,k,a,m,dep-1,mode,flag)&&walk(o,k,m,b,dep-1,mode,flag);}
static long broken=0;
static bool range(const Par&o,int mode){done.clear();skipped=false;bool flag=mode==1;vector<Piece> p=pieces(o,mode==2);for(auto&q:p)if(q.a!=q.b&&!walk(o,q.k,q.a,q.b,9,mode,flag))return false;if(!complete(p)){broken++;return false;}return true;}
static const double WS[]={.6,.3,.8,-.35,.45};static long cnt[4];static double usedw=0;
static int decide(int ch,I u,I v,I w,bool fine){Par o;if(!setpar(ch,u,v,w,o))return 1;
  if(ch==1){if(range(o,0)){usedw=0;return 2;}for(int i=0;i<5;i++){if(i==2&&!fine)break;setw(o,WS[i]);usedw=WS[i];if(range(o,1))return 2;}}
  if(ch==2||(o.G.h>0&&o.e.l>=.3))if(range(o,2))return 3;return 0;}
struct Box{double x[6];};
static double wid(int ch,const Box&q,int d){double D=q.x[2*d+1]-q.x[2*d],B=q.x[1];if(ch==2)return D*(d==1?16:1);return d==0?D/max(q.x[0],.3):d==1?D*max(.12,B*B):D*max(1.2,3.75*B);}
static long LIMIT=1L<<60,nbox=0;
static bool solve(int ch,const Box&q,int dep,long&open){if(++nbox>LIMIT){if(open++<30)printf("  limit at [%.9g %.9g] [%.9g %.9g] [%.9g %.9g]\n",q.x[0],q.x[1],q.x[2],q.x[3],q.x[4],q.x[5]);return false;}
  int d=0;for(int i=1;i<3;i++)if(wid(ch,q,i)>wid(ch,q,d))d=i;double W=wid(ch,q,d);int r=decide(ch,I(q.x[0],q.x[1]),I(q.x[2],q.x[3]),I(q.x[4],q.x[5]),W<.03);if(r){cnt[r]++;return true;}
  if(W<1e-5||dep==0){if(open++<8)printf("  open [%.9g %.9g] [%.9g %.9g] [%.9g %.9g]\n",q.x[0],q.x[1],q.x[2],q.x[3],q.x[4],q.x[5]);return false;}
  double m=.5*(q.x[2*d]+q.x[2*d+1]);Box a=q,b=q;a.x[2*d+1]=m;b.x[2*d]=m;bool A=solve(ch,a,dep-1,open),B=solve(ch,b,dep-1,open);return A&&B;}
static const double LOW[3][3]={{0,0,0},{0,-2,0},{0,0,0}},UPP[3][3]={{0,0,0},{1,16,1},{1,.0625,1}};static const int NUM[3][3]={{0,0,0},{16,36,8},{16,4,8}};
static Box rootbox(int ch,int t){int p[3]={t/(NUM[ch][1]*NUM[ch][2]),t/NUM[ch][2]%NUM[ch][1],t%NUM[ch][2]};Box q;for(int d=0;d<3;d++){double h=(UPP[ch][d]-LOW[ch][d])/NUM[ch][d];q.x[2*d]=LOW[ch][d]+h*p[d];q.x[2*d+1]=LOW[ch][d]+h*(p[d]+1);}return q;} // all ends are dyadic numbers, no rounding
#include "tests.inc"
int main(int c,char**v){for(int i=1;i<80;i++)RC[i]=rec(I(i));for(double&x:PK)x=-1;if(getenv("NMIN"))NMIN=atoi(getenv("NMIN"));if(NMIN<8)return 2;MU0=rec(I(NMIN)).h;RMA=((I(1)-I(MA))/I(MA)).h;std::string md=c>1?v[1]:"";
  if(md=="points")return points(c>2?atol(v[2]):200,c>3?atoi(v[3]):1);if(md=="control")return control();if(md=="sample")return sample(c>2?atol(v[2]):100,c>3?atoi(v[3]):1);
  if(md=="why"&&c>8){DBG=true;int ch=atoi(v[2]);double y[6];for(int i=0;i<6;i++)y[i]=atof(v[3+i]);int r=decide(ch,I(y[0],y[1]),I(y[2],y[3]),I(y[4],y[5]),true);printf("decision %d w %g\n",r,usedw);return 0;}
  if((md=="cover"||md=="one")&&c>4){int ch=atoi(v[2]),i0=atoi(v[3]),m0=atoi(v[4]),T=NUM[ch][0]*NUM[ch][1]*NUM[ch][2];long LIM=c>5?atol(v[5]):0;long open=0,k=0,bad=0;
    for(int t=0;t<T;t++)if(md=="one"?t==i0:t%m0==i0){Box q=rootbox(ch,t);long o0=open;long n0=nbox;if(LIM>0)LIMIT=nbox+LIM;bool ok=solve(ch,q,60,open)&&open==o0;k++;bad+=!ok;if(md=="one"||(LIM>0&&nbox-n0>200))printf("root %d [%g %g] [%g %g] [%g %g] boxes %ld\n",t,q.x[0],q.x[1],q.x[2],q.x[3],q.x[4],q.x[5],nbox-n0);if(ok)printf("ROOT %d %d %a %a %a %a %a %a\n",NMIN,ch,q.x[0],q.x[1],q.x[2],q.x[3],q.x[4],q.x[5]);fflush(stdout);}
    bool ok=!open&&!bad&&!broken&&k>0;printf("RESULT N %d chart %d share %d of %d: roots %ld closed %ld (empty %ld, first kind %ld, second kind %ld) open %ld roots not closed %ld broken %ld cells %ld %s\n",NMIN,ch,i0,m0,k,cnt[1]+cnt[2]+cnt[3],cnt[1],cnt[2],cnt[3],open,bad,broken,ncell,ok?"CLOSED":"NOT CLOSED");return ok?0:1;}
  return 2;}
