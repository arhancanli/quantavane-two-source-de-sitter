// PROGRAM TWO, outer charts (part 50: part 48 with the relation SUM and the option LBCUT): with all components of the B-field equation and the F4 Bianchi identity (bits 22, 23, 24).  Block sector of m_6, rk Q = 3, both signs of k, scaled letters that stay bounded for l -> infinity and for k -> 0 (k = 0 is allowed).  Written separately from hc.cpp / hcn.cpp:
//  * arithmetic: the processor rounds UP during the whole run (fesetround), an interval is stored as (-lower, upper); no neighbour-of-a-double steps;
//  * propagation: relation by relation (each relation is its own tree, the letters are updated at once), not one common graph;
//  * letters: j = 1/l, M = |k| l, alpha = l a11, beta = a22/l, gamma = l a2, g^ = l g, T^ = l T, and E^, W^, eta^, tau^, N^, theta^ = (..)/l;  charts s <= l (letter ss = s/l) and s >= l (letter o = sqrt(l/s), nu = |k| sqrt(s l));  Zc = P l or P s, or its inverse;
//  * Theorem F is NOT used (only Theorems D, E).
// use: scal SIGN SCHART ZCHART k0 k1 seconds mask [seed]        SIGN +1/-1, SCHART 1 (s<=l) 2 (s>=l), ZCHART 1 (Zc<=1) 2 (1/Zc<=1)
//      scal P file            residuals of all relations at the points of the file (15 numbers a line, order as in the start of main)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <cstring>
using namespace std; static const double INF=HUGE_VAL;
struct Iv{double n,h;};                                        // the interval [-n,h]
static inline double pp(double a,double b){return (a==0||b==0)?0.:a*b;}
static inline double m4(double a,double b,double c,double d){return max(max(a,b),max(c,d));}
static inline Iv add(Iv a,Iv b){return{a.n+b.n,a.h+b.h};}
static inline Iv sub(Iv a,Iv b){return{a.n+b.h,a.h+b.n};}
static inline Iv mul(Iv a,Iv b){return{m4(pp(-a.n,b.n),pp(a.n,b.h),pp(a.h,b.n),pp(-a.h,b.h)),m4(pp(a.n,b.n),pp(-a.n,b.h),pp(-a.h,b.n),pp(a.h,b.h))};}
static inline Iv sqr(Iv a){ double u=pp(a.n,a.n),v=pp(a.h,a.h); if(a.n>=0&&a.h>=0)return{0,max(u,v)}; return a.n<0?Iv{pp(-(-a.n),-a.n),v}:Iv{pp(-(-a.h),-a.h),u}; }
static inline Iv dvd(Iv z,Iv b){                                // contains every a with a*b in z
  if(b.n<0||b.h<0){ double zl=-z.n,bl=-b.n; double q[4]={zl/bl,zl/b.h,z.h/bl,z.h/b.h},r[4]={z.n/bl,z.n/b.h,(-z.h)/bl,(-z.h)/b.h}; for(double t:q)if(t!=t)return{INF,INF}; for(double t:r)if(t!=t)return{INF,INF}; return{m4(r[0],r[1],r[2],r[3]),m4(q[0],q[1],q[2],q[3])}; }
  if(b.n==0&&b.h>0){ if(z.n<0)return{z.n/b.h,INF}; if(z.h<0)return{INF,z.h/b.h}; }
  if(b.h==0&&b.n>0){ if(z.n<0)return{INF,z.n/b.n}; if(z.h<0)return{z.h/b.n,INF}; }
  return{INF,INF}; }
// z.n<0: z.l=-z.n>0.  b in [0,b.h]: a >= z.l/b.h, -lower = -(z.l)/b.h = z.n/b.h.  b in [-b.n,0]: a <= -(z.l)/b.n = z.n/b.n ; z.h<0: a >= z.h/(-b.n) = |z.h|/b.n, -lower = z.h/b.n
struct Nd{char op;int a,b;double c;}; static vector<Nd> G; struct Rel{int lo,hi,bit;bool ge;string nm;}; static vector<Rel> R;
struct X{int i;}; static X nd(char o,int a,int b,double c=0){G.push_back({o,a,b,c});return{(int)G.size()-1};}
struct Vr{int v;}; struct T_{ // a term is rebuilt for every relation: closures of the text
  int k; };
// expression = shared pointer free: small tree type
struct Ex{ char op; double c; int v; int l,r; }; static vector<Ex> P;                      // pool of formulas
struct F{int i;}; static F mk(char o,double c,int v,int l,int r){P.push_back({o,c,v,l,r});return{(int)P.size()-1};}
static F cn(double c){return mk('c',c,0,0,0);} static F V(int v){return mk('v',0,v,0,0);}
static F operator+(F a,F b){return mk('+',0,0,a.i,b.i);} static F operator-(F a,F b){return mk('-',0,0,a.i,b.i);} static F operator*(F a,F b){return mk('*',0,0,a.i,b.i);} static F operator*(double c,F a){return cn(c)*a;} static F q2(F a){return mk('s',0,0,a.i,0);}
static int lay(int i){ Ex e=P[i]; int a=0,b=0; if(e.op!='c'&&e.op!='v'){a=lay(e.l); if(e.op!='s')b=lay(e.r);} G.push_back({e.op,e.op=='v'?e.v:a,b,e.c}); return (int)G.size()-1; }
static unsigned MASK=~0u; static void rel(int bit,const char*nm,F a,F b,bool ge=false){ int lo=G.size(); lay((a-b).i); R.push_back({lo,(int)G.size(),bit,ge,nm}); }
enum{c_,j_,M_,p_,o_,o2_,nu_,Zc_,x_,y_,al,be,ga,U_,Cc,Dd,p12,p21,g_,T_v,Eh,e_,se_,kR_,sk_,rr_,v2_,R_,su_,mu_,q11,qb,q22,S1,S2,X11,X12,X22,g11,g12,g22,C1,C2,ep_,th_,W_,h_,tau_,N_,w1_,w2_,X2_,ec_,ps_,oa_,ob_,og_,om_,rh_,tf_,t1_,t2_,t3_,t4_,t5_,t6_,t7_,t8_,t9_,C3_,HE_,um_,up_,Dt_,Ul_,ve_,ss_,ot_,Bj_,cs_,sn_,hq_,hd_,hs_,HH_,Yj_,k0_,kz_,xs_,u1_,u2_,u3_,u4_,u5_,u6_,Ka_,Kb_,oA_,oB_,P1_,RH_,G1_,rb_,Rk_,VN};
static const char*NM[]={"|k|","j","M","s/l","o","o2","nu","Zc","x","y","alpha","beta","gamma","U","c","d","p12","p21","g^","T^","E^","e","se","kR","skR","rr","v2","R","su","mu","q11","qb","q22","S1","S2","X11","X12","X22","g11","g12","g22","C1","C2","etap^","theta^","W^","eta^","tau^","N^","a1/s","a2/s","X2","e_l","psi","w a11","w a22","w a2","w","rho","F4","t1","t2","t3","t4","t5","t6","t7","t8","t9","C3","eta-eta'","um","up","Dt","U.","2-e","se-sk","w tau","j b","cos","sin","hq","hd","hs","HH","jY","j k0","kz","j x/s","u1","u2","u3","u4","u5","u6","kap2 al2","kap2 b2","w al","w b","P1","RH","G1","rb","R/k"};
static void build(int sg,int sc,int zc){ auto v=[&](int i){return V(i);}; double s=sg; F one=cn(1); F c=v(c_),j=v(j_),M=v(M_),x=v(x_),y=v(y_),a=v(al),b=v(be),g=v(ga),U=v(U_),C=v(Cc),D=v(Dd),P12=v(p12),P21=v(p21),gh=v(g_),T=v(T_v),E=v(Eh),e=v(e_),W=v(W_),h=v(h_),t=v(tau_),n=v(N_),ep=v(ep_),th=v(th_),su=v(su_),mu=v(mu_),kR=v(kR_),sk=v(sk_),se=v(se_),v2=v(v2_),rr=v(rr_);
  F jj=q2(j),Z=v(Zc_); F p=sc==1?v(p_):one, o2=sc==1?one:v(o2_), Q1=sc==1?M:v(nu_)*v(o2_), Q2=sc==1?M*v(p_):v(nu_); F K=.5*(M*(one+jj)), k2=q2(c), kk=one+k2;
  auto zr=[&](int bit,const char*nm,F lhs,F rhs){ if(zc==1)rel(bit,nm,lhs,Z*rhs); else rel(bit,nm,Z*lhs,rhs); };       // lhs = Zc * rhs
  F alj=.5*(jj*a+b), a1j=.5*(jj*a-b), yj=y*j, a2j=jj*g, fh=C+jj*D, Vv=one-e-kR, vv=q2(C)+q2(P21)+jj*(q2(D)+q2(P12)), G4=4*gh+T, u1=one-U;
  rel(0,"c=Mj",c,M*j); rel(0,"alpha",a,x+y); rel(0,"beta",b,x-y); if(sc==2){rel(0,"o2",v(o2_),q2(v(o_)));rel(0,"M=nu o",M,v(nu_)*v(o_));}
  rel(0,"mu",mu,sc==1?q2(M)*v(p_):q2(v(nu_))); rel(0,"su",sc==1?su:o2*su,sc==1?v(p_)*u1:u1); rel(0,"ec",v(ec_)*(one+jj),one-jj);
  rel(0,"w1",p*v(w1_),o2*a1j); rel(0,"w2",p*v(w2_),o2*a2j); rel(0,"X2",p*v(X2_),o2*(v(ec_)*q2(x)));
  rel(0,"N",p*n,2*(o2*(q2(yj)+q2(a1j)+2*q2(a2j)))); rel(0,"tau",t,q2(b)+jj*(q2(a)+q2(g))+q2(jj*g)); rel(0,"W",W,v(q11)+v(qb)+jj*(v(q22)+v(qb))); rel(0,"h",h,v(g22)+jj*(v(g11)+v(g12))+q2(jj)*v(g12));
  zr(0,"e",e,o2*E); zr(0,"se",se,p*E); zr(0,"v2",v2,q2(rr)); zr(0,"kR",s*kR,Q1*(jj*rr)); zr(0,"skR",s*sk,Q2*(jj*rr)); zr(0,"R",v(R_),(sc==1?j:v(o_)*j)*rr); rel(0,"rr",s*rr,Q1*fh-Q2*U);
  rel(1,"q11be",v(q11)*q2(b),q2(jj)*(v(q22)*q2(a))); rel(1,"qbbe",v(qb)*q2(b),q2(jj)*(v(q22)*q2(g))); rel(1,"q11ga",v(q11)*q2(g),v(qb)*q2(a));
  rel(2,"V",E*(cn(2)-e),jj*(v2+6*gh+T)+h+W); rel(3,"I",su*(one+U)+mu*jj,jj*(2*gh+T)+W+h+2*n); rel(4,"X",jj*T+t+h+2*n+4*alj+4*s*(M*(jj*x)),4*(jj*gh));
  rel(5,"A",mu+v2+4*s*(M*x)+2*(M*K),2*gh+2*s*M); F mn=sc==1?M:v(nu_), rbb=v(rb_); rel(0,"rb",rbb,sc==1?fh-v(p_)*U:v(o2_)*fh-U); rel(0,"rr2",s*rr,mn*rbb); zr(5,"psi",v(ps_),mn*q2(rbb)); rel(5,"psiM",sc==1?M*v(ps_):M*v(ps_),sc==1?v2:v(o_)*v2);          // ps = psi (s<=l) or o psi (s>=l), psi = r r_abs/|k|: regular at k = 0
  F Rk=v(Rk_); zr(0,"Rk",Rk,rbb); rel(0,"R=kRk",s*v(R_),c*Rk); rel(0,"kR=k*R",s*kR,c*v(R_)); rel(0,"sk2",sk,mu*(jj*Rk)); rel(0,"ERk",E*Rk,e*fh-U*se);                       // R/k = P (f - s U)
  rel(0,"se2",o2*se,p*e); rel(0,"sk3",o2*sk,p*kR);
  if(zc==1)rel(12,"CS",p*(Z*(h*(t*q2(U)))),q2(ep),true); else rel(12,"CS",p*(h*(t*q2(U))),Z*q2(ep),true);                                                                   // eta'^2 <= P s U^2 eta tau
  rel(21,"CS2",p*(e*((cn(2)-e)*(t*q2(U)))),o2*q2(ep),true);                                                                                     // bit 21: needs L >= 0.  The same with eta <= E(2-e): no Zc
  rel(15,"SbR",su*u1+mu*jj+E+2*(jj*gh),2*(U*sk)+E*Rk+jj*v2+2*(h-ep+n)); rel(13,"U+Phi",fh*(e+kR)+U*(se-sk)+h+W,2*th+E+jj*G4);
  rel(5,"G1",M*v(G1_),gh); if(sc==1)rel(5,"A/k",M*v(p_)+v(ps_)+4*s*x,2*v(G1_)+2*(cn(s)-K)); else rel(5,"A/k",v(nu_)+v(ps_)+4*s*(v(o_)*x),v(o_)*(2*v(G1_)+2*(cn(s)-K)));
  rel(6,"r",C+D,2*Vv); rel(6,"E",U*su+fh-vv,E+jj*G4+W); rel(7,"D",(one+jj)*kk,4*s*(M*jj)+2*(jj*G4)+vv+t+h+W);
  F D3=su*u1+q2(one-C)+q2(P21)+jj*(q2(one-D)+q2(P12)); rel(8,"C",2*s*(M*jj)-4*alj,jj*(2*gh+T)+W+D3+E*e); rel(8,"S2",4*(jj*gh)+W+D3+E*e+mu*jj+2*(M*(jj*K))+jj*v2,4*s*(M*jj)+h+2*n+t);
  F lY=4*s*(M*y), X4=4*v(X2_); F xw=x*v(w1_);                                                                       // l Y = 4(k l y + e x^2 l/s + 2 x (a1/s)/(1+j^2))
  F ra=kk-(2*s*M+G4+lY+q2(a)+q2(g)+v(q22)+v(qb)+v(g11)+v(g12)+q2(D)+q2(P12)); rel(9,"(a)",(one+jj)*(ra-X4),8*xw);
  F rb=kk-(jj*(2*s*M+G4-lY)+q2(b)+q2(jj*g)+v(q11)+v(qb)+v(g22)+q2(jj)*v(g12)+q2(C)+q2(P21)); rel(10,"(b)",(one+jj)*(rb+jj*X4)+8*(jj*xw),cn(0));
  rel(11,"(c)",kk,jj*(2*s*M+G4)+4*(a1j+alj*v(w1_))+jj*q2(a)+q2(jj*g)+v(qb)+jj*v(q22)+jj*(v(g11)+jj*v(g12))+q2(C)+jj*q2(P12));
  rel(11,"(d)",jj*kk+4*(a1j+alj*v(w1_)),jj*(2*s*M+G4)+jj*q2(g)+q2(b)+v(q11)+jj*v(qb)+v(g22)+jj*v(g12)+q2(P21)+jj*q2(D));
  rel(12,"U",U*(se-sk-su)+ep,th-W); rel(13,"Phi",vv-fh*Vv+h-ep,th-W); rel(14,"th",q2(th)*t,q2(jj*T)*W); rel(15,"Sb",su*u1+mu*jj+E+2*(jj*gh)+U*se,2*(U*sk)+e*fh+jj*v2+2*(h-ep+n));
  F cd=C-jj*D; rel(16,"X11",v(X11),(p*U-o2*cd)*a-2*(o2*(jj*(P12*g)))); rel(16,"X22",v(X22),(p*U+o2*cd)*b-2*(o2*(jj*(P21*g)))); rel(16,"X12",v(X12),p*(U*g)-o2*(P12*b+P21*a));
  zr(16,"g11",p*v(g11),q2(v(X11))); zr(16,"g12",p*v(g12),q2(v(X12))); zr(16,"g22",p*v(g22),q2(v(X22))); zr(16,"C1",p*v(C1),v(X11)*v(X12)); zr(16,"C2",p*v(C2),v(X22)*v(X12)); zr(16,"etap",ep,U*(b*v(X22)+jj*(a*v(X11)+g*v(X12))+q2(jj)*(g*v(X12))));
  rel(17,"S1",q2(v(S1)),v(q11)*v(qb)); rel(17,"S2",q2(v(S2)),v(q22)*v(qb)); rel(17,"S1a",v(S1)*g,v(qb)*a); rel(17,"S2a",jj*(v(S2)*g),v(qb)*b);
  rel(18,"(e)",C*P21+jj*(D*P12)+4*(jj*g)+4*(alj*v(w2_))+2*(jj*(g*x))+jj*(v(C1)+v(C2)),v(S1)+jj*v(S2));
  rel(19,"M0off",4*s*(M*(jj*g))+4*(x*v(w2_))+2*(alj*g)+jj*v(C1)+v(C2),v(S1)+v(S2)+C*P12+D*P21);
  // B-field equation, components not contained in r, U, Phi, and the Bianchi identity of F4.  w = kappa sqrt(P s), rho = sqrt(P s), t1..t6 = products (P/s) A A H.  The sign of the Bianchi identity depends on the orientation (gamma >= 0 is a choice), so its square is used.
  F oa=v(oa_),ob=v(ob_),og=v(og_),om=v(om_),rh=v(rh_),tf=v(tf_); zr(22,"oa2",q2(oa),p*v(q11)); zr(22,"ob2",q2(ob),p*v(q22)); zr(22,"og2",q2(og),p*v(qb)); rel(22,"oag",oa*g,og*a); rel(22,"obg",ob*(jj*g),og*b); rel(22,"om11",oa,om*(j*a)); rel(22,"om22",j*ob,om*b); rel(22,"om12",og,om*(j*g)); zr(22,"rho2",q2(rh),p);
  zr(22,"t1",p*v(t1_),o2*(jj*(a*v(X11)))); zr(22,"t2",p*v(t2_),o2*(b*v(X22))); zr(22,"t3",p*v(t3_),o2*(jj*(g*v(X11)))); zr(22,"t4",p*v(t4_),o2*(b*v(X12))); zr(22,"t5",p*v(t5_),o2*(jj*(a*v(X12)))); zr(22,"t6",p*v(t6_),o2*(jj*(g*v(X22))));
  rel(22,"Bd",.5*(C-D),v(t1_)-v(t2_)+U*og); rel(22,"B12",P12,2*v(t3_)+(one+jj)*v(t4_)+U*ob); rel(22,"B21",P21+U*oa,(one+jj)*v(t5_)+2*v(t6_));
  zr(23,"F4",tf-om*t,j*(v(X12)*cd+v(X22)*P12-v(X11)*P21)); rel(23,"F4T",q2(tf),q2(rh*(jj*T))); zr(23,"F4th",om*tf,p*th);
  rel(24,"e-m",P21*(C-D)-P12*cd+4*(jj*g)+4*(alj*v(w2_))+2*(jj*(g*x))+jj*(v(C1)+v(C2))+4*s*(M*(jj*g))+4*(x*v(w2_))+2*(alj*g)+jj*v(C1)+v(C2),2*v(S1)+(one+jj)*v(S2));        // (e) minus M0off: near l = 1 it gives gamma without the large terms
  rel(24,"C1C1",q2(v(C1)),v(g11)*v(g12)); rel(24,"C2C2",q2(v(C2)),v(g22)*v(g12));
  // NEW, bits 25 to 27.  Frame in which Q2 is diagonal: b >= 0 half the difference of its eigenvalues, a1 = b cos, a2 = b sin.  S0 = (1-j^2)/2, S1 = (1+j^2)/2.  hq, hd, hs = j^2 (off-diagonal, half difference, trace) of H2 in that frame (s >= l: times l/s).
  F Bj=v(Bj_),cs=v(cs_),sn=v(sn_),S0=.5*(one-jj),S1=.5*(one+jj),hq=v(hq_),hd=v(hd_),hs=v(hs_),HH=v(HH_),Yj=v(Yj_),k0=v(k0_),xs=v(xs_),m2=q2(S0*sn),RH=v(RH_),P1=v(P1_);
  rel(25,"p1",Bj*cs,a1j); rel(25,"p2",Bj*sn,a2j); rel(25,"p3",q2(cs)+q2(sn),one); rel(25,"p4",q2(Bj),q2(a1j)+q2(a2j));
  rel(25,"kz",p*v(kz_),jj*(sc==1?q2(2*x-s*(M*p)):q2(2*(v(o_)*x)-s*v(nu_)))); rel(25,"k0",k0,2*(k2*S1)+t+12*s*(M*(jj*x))+v(kz_));
  rel(25,"Z>=",jj*(th-W),m2*(jj*(2*gh+T)+k0),true);                                              // kappa T-W = (2g+T+k0) mu^2+R^2+R^H, R^2, R^H >= 0
  rel(25,"ot",q2(v(ot_)),q2(rh)*(W*t)); zr(25,"F4b",tf-v(ot_),j*(v(X12)*cd+v(X22)*P12-v(X11)*P21));      // w tau: w alone is not bounded, (w tau)^2 = P s W tau is
  rel(26,"SR",(one+jj)*(jj*(G4+4*gh)+W+v(q11)+v(qb)+v(g22)+q2(jj)*v(g12)+jj*v2+k2*jj+q2(P21)+q2(C)-su*(one+U)-one-2*b-jj*(2*a+q2(a)+q2(g)+lY+X4)),8*(jj*xw));      // l(C)-2l(E)-l(V)+(a), divided by l^2
  // new in part 50: the sum rule combined with (b) and (c); exact, both signs of k; every term except (j gamma)^2 has a fixed sign
  { F su3=jj*(G4+4*gh)+W+jj*v2+k2*jj+q2(C)+v(qb)+jj*v(q22)+jj*(v(g11)+jj*v(g12))+jj*q2(P12); if(sc==1)rel(26,"SUM",p*(su3+p*q2(U))+q2(jj*a),p*(jj*q2(g))+q2(b+p)+p*q2(one+b)); else rel(26,"SUM",o2*su3+q2(U)+q2(o2*(jj*a)),o2*(jj*q2(g))+q2(o2*b+one)+o2*q2(one+b)); }
  rel(27,"hq",hq,jj*(cs*v(X12))-.5*(sn*(jj*v(X11)-v(X22)))); rel(27,"hd",hd,.5*(cs*(jj*v(X11)-v(X22)))+jj*(sn*v(X12))); rel(27,"hs",hs,jj*v(X11)+v(X22)); rel(27,"HH",HH,2*(S1*hq)-S0*(sn*hs));
  zr(27,"Yj",p*Yj,o2*HH); zr(27,"u1",p*v(u1_),q2(hq)); zr(27,"u2",p*v(u2_),hq*hs); zr(27,"u3",p*v(u3_),hq*hd); zr(27,"u4",p*v(u4_),hs*hd); zr(27,"u5",p*v(u5_),q2(hs)); zr(27,"u6",p*v(u6_),q2(hd)); rel(27,"us",2*v(u1_)+2*v(u6_)+.5*v(u5_),v(g22)+q2(jj)*(v(g11)+2*v(g12))); rel(27,"u15",q2(v(u2_)),v(u1_)*v(u5_)); rel(27,"u16",q2(v(u3_)),v(u1_)*v(u6_)); rel(27,"u56",q2(v(u4_)),v(u5_)*v(u6_)); rel(27,"xs",p*xs,jj*(o2*x));
  F Ka=v(Ka_),Kb=v(Kb_),oA=v(oA_),oB=v(oB_); rel(27,"Ks",Ka+Kb,.5*(v(q11)+v(q22))+v(qb)); rel(27,"Kr",Ka*q2(Bj),Kb*q2(alj)); rel(27,"oA",2*oA,oa+ob); rel(27,"oB1",2*(oB*cs),oa-ob); rel(27,"oB2",oB*sn,og);
  rel(27,"P1",P1,jj*(th-W-q2(U)*(q2(oa)+q2(og)+jj*(q2(ob)+q2(og)))));
  rel(27,"RH",RH,m2*(h+jj*v2)+2*(S1*v(u1_))-2*(S0*(sn*v(u2_))));
  rel(27,"P1b",P1,m2*(jj*(2*gh+T)+k0)+RH+q2(Yj)*t-2*(U*(Yj*(2*(S0*(cs*(oA*alj+oB*Bj)))+4*(S1*(oA*Bj))))));
  F E3=2*(S0*(alj*a1j))+2*(S1*q2(Bj)), dH=P21*a-P12*b+g*(jj*D-C), aa=oA*alj-oB*Bj;
  rel(27,"(8)",8*(jj*(q2(Bj)+alj*(a1j*v(w1_)+a2j*v(w2_))))-2*(alj*P1)+4*(S0*(a1j*(q2(alj)+q2(Bj))))+8*(S1*(alj*q2(Bj)))+4*((s*(jj*M)+xs)*E3)+2*(Bj*(2*(S1*v(u4_))+2*(S0*(cs*(.25*v(u5_)+v(u6_))))-2*(S0*(sn*v(u3_)))))
     ,2*((one+q2(U*rh))*(jj*(2*(S0*(a1j*(Ka+Kb)))+4*(S1*(Kb*alj)))))+2*(jj*(Bj*(Yj*dH)))+2*(U*(aa*(Yj*(2*(S0*(cs*alj))+2*(S1*Bj))+jj*(S0*(sn*(cs*(C-D)+sn*(P12+P21))))))));
  // Bit 28.  eta-eta' = (P/s) tr(m B H), H = s U A+B: no letter in it is multiplied by s.  t1..t9 = products (P/s) A H; dividing by s U -+ (l c-j d) shows that they go to 0 for s/l -> infinity.  (U)-(Phi) then has bounded terms only.
  F t7=v(t7_),t8=v(t8_),t9=v(t9_),C3=v(C3_),HE=v(HE_); F um=v(um_),up=v(up_); rel(28,"um",um,p*U-o2*cd); rel(28,"up",up,p*U+o2*cd);       // letters, so that the graded text does not split the products um t
  rel(28,"HE",HE,h-ep); rel(28,"HEt",HE+cd*(v(t1_)-v(t2_))+2*(jj*(P12*v(t3_)))+(one+jj)*(jj*(P12*v(t4_))+P21*v(t5_))+2*(P21*v(t6_)),cn(0));
  rel(28,"C3",q2(C3),v(g11)*v(g22)); rel(28,"dt1",um*v(t1_),o2*(jj*(v(g11)+2*(P12*v(t3_))))); rel(28,"dt2",up*v(t2_),o2*(v(g22)+2*(P21*v(t6_))));
  rel(28,"dt3",p*(U*v(t3_)),o2*(jj*(v(C1)+P12*t8)+P21*v(t1_))); rel(28,"dt4",up*v(t4_),o2*(v(C2)+2*(P21*t7))); rel(28,"dt5",um*v(t5_),o2*(jj*(v(C1)+2*(P12*t7))));
  rel(28,"dt6",p*(U*v(t6_)),o2*(jj*(v(C2)+P12*v(t2_))+P21*t9)); rel(28,"dt7",p*(U*t7),o2*(jj*(v(g12)+P12*v(t4_))+P21*v(t5_))); rel(28,"dt8",up*t8,o2*(C3+2*(P21*v(t3_)))); rel(28,"dt9",um*t9,o2*(jj*(C3+2*(P12*v(t6_)))));
  // the same solved for t3, t6, t7 (otherwise nothing starts to contract): w (um up-4 j^2 o2^2 p12 p21) t = o2 (...), w = p U, um+up = 2 w
  F uu=um*up, Dt=v(Dt_), oj=o2*jj; rel(28,"Dt",Dt,(p*U)*(uu-4*(jj*(q2(o2)*(P12*P21)))));
  rel(28,"st3",Dt*v(t3_),oj*(uu*v(C1)+o2*(um*(P12*C3)+up*(P21*v(g11))))); rel(28,"st6",Dt*v(t6_),oj*(uu*v(C2)+o2*(um*(P12*v(g22))+up*(P21*C3)))); rel(28,"st7",Dt*t7,oj*(uu*v(g12)+o2*(um*(P12*v(C2))+up*(P21*v(C1)))));
  { F u1c=one-C,u1d=one-D; rel(28,"KR",kR*fh+E*Rk+U*sk+U*su+q2(P21)+jj*q2(P12)+2*HE,C*u1c+jj*(D*u1d)+h);      // (U)-(Phi) with (r) and (ERk) put in: (f-sU)[P k^2 (f+sU)+e] = l c(1-c)+j d(1-d)-sU(1-U)-l p21^2-j p12^2+eta-2(eta-eta'); the three terms on the left have one sign
  }
  rel(28,"Ul",v(Ul_),U); rel(28,"ve",v(ve_),cn(2)-e); rel(28,"ss",v(ss_),se-sk); rel(28,"V'",E*v(ve_),jj*(v2+6*gh+T)+h+W);      // products that must stay in one piece
  rel(28,"U-Phi",v(Ul_)*(v(ss_)-su),.5*((C-D)*cd)+q2(P21)+jj*q2(P12)-h+2*HE);
  if(sg>0){ rel(20,"ThD1",cn(.4000001)+c,K,true); rel(20,"ThD2",cn(2)+c,3*K,true); } else rel(20,"ThE",cn(.4000001),K,true); }
static Iv z[8192];
static bool revise(const Rel&r,Iv*D){ int a=r.lo,b=r.hi; for(int i=a;i<b;i++){ const Nd&q=G[i]; switch(q.op){case 'v':z[i-a]=D[q.a];break;case 'c':z[i-a]={-q.c,q.c};break;case '+':z[i-a]=add(z[q.a-a],z[q.b-a]);break;case '-':z[i-a]=sub(z[q.a-a],z[q.b-a]);break;case '*':z[i-a]=mul(z[q.a-a],z[q.b-a]);break;default:z[i-a]=sqr(z[q.a-a]);} }
  Iv&t=z[b-1-a]; t.n=min(t.n,0.); if(!r.ge)t.h=min(t.h,0.); if(!(t.n+t.h>=0))return false;
  auto cut=[&](int i,Iv w){ Iv&u=z[i-a]; if(w.n<u.n)u.n=w.n; if(w.h<u.h)u.h=w.h; return u.n+u.h>=0; };               // rounded up: an empty interval may survive as a point, never the other way
  for(int i=b-1;i>=a;i--){ const Nd&q=G[i]; Iv w=z[i-a]; switch(q.op){ case 'v': if(w.n<D[q.a].n)D[q.a].n=w.n; if(w.h<D[q.a].h)D[q.a].h=w.h; if(!(D[q.a].n+D[q.a].h>=0))return false; break; case 'c': break;
     case '+': if(!cut(q.a,sub(w,z[q.b-a]))||!cut(q.b,sub(w,z[q.a-a])))return false; break; case '-': if(!cut(q.a,add(w,z[q.b-a]))||!cut(q.b,sub(z[q.a-a],w)))return false; break;
     case '*': if(!cut(q.a,dvd(w,z[q.b-a]))||!cut(q.b,dvd(w,z[q.a-a])))return false; break;
     default: { if(w.h<0)return false; double H=sqrt(w.h),nl=w.n<0?w.n/sqrt(-w.n):0; Iv&u=z[q.a-a]; Iv k={H,H}; if(-u.n>nl&&nl<0)k.n=nl; if(u.h<-nl&&nl<0)k.h=nl; if(!cut(q.a,k))return false; } } }
  return true; }
// nl = -(lower bound of sqrt(z.l)): sqrt(-w.n) rounded up, (w.n)/that rounded up = -(z.l/up) >= -sqrt(z.l).  If u.l > -(lower) no negative root is possible: a >= lower.
struct Bx{Iv v[VN];int d;}; static double CUT=0; static bool incut(const Bx&b,int sc); static double Wt[VN]; static double TOL=1e-7, NT=0;      // TOL, NT: only for the MAP mode (NUMERICAL): coarse boxes, and the neighbourhood |U-1|,|c-1|,|d-1| <= NT of the nilpotent family left out
static bool contract(Bx&b){ for(int q=0;q<8;q++){ double w0[VN],g=0; for(int i=0;i<VN;i++)w0[i]=b.v[i].n+b.v[i].h; for(const Rel&r:R)if(MASK>>r.bit&1)if(!revise(r,b.v))return false; for(int i=0;i<VN;i++)if(Wt[i]>0){double a=w0[i],n=b.v[i].n+b.v[i].h; g=max(g,(a-n)*Wt[i]/(a*Wt[i]+.02));} if(g<.12)break; } return true; }
static bool split(const Bx&b,Bx&x,Bx&y){ int k=-1;double g=TOL; for(int i=0;i<VN;i++){double w=(b.v[i].n+b.v[i].h)*Wt[i]; if(w>g){g=w;k=i;}} if(k<0)return false; double lo=-b.v[k].n,hi=b.v[k].h,m=lo+(hi-lo)*.5; x=y=b; x.v[k].h=m; y.v[k].n=-m; x.d=y.d=b.d+1; return true; }
// start box (bounds by hand), used by the search and by the control K
static void start(Bx&r,int sg,int sc,double k0,double k1){ r.d=0; for(int i=0;i<VN;i++){r.v[i]={INF,INF};Wt[i]=0;} auto set=[&](int i,double l,double h,double w){r.v[i]={-l,h};Wt[i]=w;};
  double Mm=sg>0?2*min(.4000001+k1,(2+k1)/3*1.0000001):.8000002; set(c_,k0,k1,k0>0?2/k1:2); set(j_,0,1,2); set(M_,0,Mm,sc==1?2:1); if(sc==1)set(p_,0,1,1.5); else {set(o_,0,1,1.5);set(o2_,0,1,0);set(nu_,0,8,1);} set(Zc_,0,1,1.2);
  set(x_,-5.5,5.5,1);set(y_,-3.5,3.5,1);set(al,-5,5,.7);set(be,-5,5,1);set(ga,0,3.5,.6);set(U_,-1.42,1.42,1);for(int i:{Cc,Dd})set(i,-3.5,3.5,.8);for(int i:{p12,p21})set(i,-3.5,3.5,.6);set(g_,0,3,.8);set(T_v,0,12,.5);set(Eh,0,INF,0);set(e_,0,2,1);set(R_,-1,1,1);set(mu_,0,64,0);set(v2_,0,64,0);for(int i:{q11,qb,q22,g11,g12,g22})set(i,0,12,.3);for(int i:{W_,h_,tau_,N_,X2_,ps_,G1_})set(i,0,INF,0); set(cs_,-1,1,0);set(sn_,0,1,0);for(int i:{Bj_,k0_,kz_,u1_,u5_,u6_,Ka_,Kb_,RH_})set(i,0,INF,0);set(ec_,0,1,0);set(w1_,-.75,.75,1);set(w2_,0,.75,.6);
}
static double sq1(Iv a){return max(pp(a.n,a.n),pp(a.h,a.h));} static double ab(Iv a){return max(a.n,a.h);}
//CUTBEGIN
// LBCUT: boxes that lie in the region of the chart LB=1 of nil.cpp, rho^2 = j^2+1/(P l)+U^2+c^2+p21^2+|1+a22/l|+|1-s/l|+q11+qb+g22 <= LBCUT^2 (Z-chart 2 only)
static double LBC=0,HC=0;      // HCUT: boxes in the region of the chart BIG=1 of nil.cpp: j^2+1/Zc+R2/Sigma <= HCUT^2, s/l >= 0.25 (points with Sigma < CUT^2 belong to the inner charts, so Sigma >= CUT^2 may be used)
static double ab(Iv a); static double sq1(Iv a); static bool inh(const Bx&b,int sc){ const Iv*v=b.v; Iv one={-1,1}; if(!(CUT>0)||(sc==1&&!(-v[p_].n>=.25)))return false; double r2=sq1(v[be])+v[q11].h+v[qb].h+v[g22].h+sq1(v[p21])+ab(sub(one,v[Cc]))+ab(v[su_]); return sq1(v[j_])+v[Zc_].h+r2/(CUT*CUT*(1-1e-12))<=HC*HC*(1-1e-12); }
 static double ab(Iv a); static double sq1(Iv a); static bool inlb(const Bx&b,int sc){ const Iv*v=b.v; Iv one={-1,1}; double z=v[Zc_].h,d; if(sc==1)d=ab(sub(one,v[p_])); else { double lo=-v[o2_].n; if(!(lo>0))return false; z=z/lo; d=1/lo-1; } double S=sq1(v[j_])+z+sq1(v[U_])+sq1(v[Cc])+sq1(v[p21])+ab(add(one,v[be]))+d+v[q11].h+v[qb].h+v[g22].h; return S<=LBC*LBC*(1-1e-12); }
static bool incut(const Bx&b,int sc){ const Iv*v=b.v; (void)sc; Iv one={-1,1}; double S=2*v[M_].h+4*v[g_].h+v[T_v].h+sq1(v[al])+sq1(v[be])+sq1(v[ga])+v[q11].h+v[q22].h+v[qb].h+v[g11].h+v[g12].h+v[g22].h+sq1(v[p12])+sq1(v[p21])+ab(sub(one,v[Cc]))+ab(sub(one,v[Dd]))+ab(v[su_]); return S<=CUT*CUT*(1-1e-12); }   // rounded up; Sigma of mknil.py
//CUTEND
static double val(int i,const double*D){ const Nd&q=G[i]; switch(q.op){case 'v':return D[q.a];case 'c':return q.c;case '+':return val(q.a,D)+val(q.b,D);case '-':return val(q.a,D)-val(q.b,D);case '*':return val(q.a,D)*val(q.b,D);default:{double t=val(q.a,D);return t*t;}} }
static double mag(int i,const double*D){ const Nd&q=G[i]; switch(q.op){case 'v':return fabs(D[q.a]);case 'c':return fabs(q.c);case '+':case '-':return mag(q.a,D)+mag(q.b,D);case '*':return mag(q.a,D)*mag(q.b,D);default:{double t=mag(q.a,D);return t*t;}} }
static void letters(const double*q,int sg,int sc,int zc,double*D){       // from the 15 numbers of a point (units F0 = 1, not divided by P)
  double k=q[0],S=q[1],P0=q[3],l=S+sqrt(S*S-1),j=1/l,s=q[2]/P0,g=q[4]/P0,T=q[5]/P0,a_=q[6]/P0,x=q[7]/P0,a2=q[8]/P0,ka=q[9],U=q[10],C=q[11]+q[12],DD=q[11]-q[12],b12=q[13]+q[14],b21=q[13]-q[14]; double ka0=ka; if(a2<0){a2=-a2;b12=-b12;b21=-b21;ka=-ka;} double sh=(l-j)/2,a1=(x-S*a_)/sh,y=S*a1+sh*a_,c=fabs(k),a11=a_+a1,a22=a_-a1,f=l*C+j*DD,r=k*(f-s*U),RA=P0*r,H=(C+DD)/2+k*RA,qq=ka*ka,om=l/s,o=sqrt(om),h11=(s*U-l*C+j*DD)*a11-2*b12*j*a2,h22=(s*U+l*C-j*DD)*a22-2*l*b21*a2,h12=s*U*a2-b12*j*a22-l*b21*a11,PS=P0/s;
  double e=1-H,E=e/P0,ez=sc==1?1:om,Zc=sc==1?P0*l:P0*s,xs=sc==1?1:om; D[c_]=c;D[j_]=j;D[M_]=c*l;D[p_]=s/l;D[o_]=o;D[o2_]=om;D[nu_]=c*sqrt(s*l);D[Zc_]=zc==1?Zc:1/Zc;D[x_]=x;D[y_]=y;D[al]=l*a11;D[be]=a22*j;D[ga]=l*a2;D[U_]=U;D[Cc]=C;D[Dd]=DD;D[p12]=b12;D[p21]=b21;D[g_]=l*g;D[T_v]=l*T;D[Eh]=E*j;D[e_]=e;D[se_]=s*j*e;D[kR_]=k*RA;D[sk_]=s*j*k*RA;D[rr_]=sc==1?r:r*o;D[v2_]=r*RA*l;D[R_]=RA;D[su_]=s*j*(1-U);D[mu_]=c*c*s*l;
  D[q11]=qq*a11*a11;D[qb]=qq*a2*a2;D[q22]=qq*a22*a22;D[S1]=qq*a2*a11;D[S2]=qq*a2*a22;D[X11]=h11*xs;D[X12]=h12*xs;D[X22]=h22*j*j*xs;D[g11]=l*l*PS*h11*h11;D[g12]=l*l*PS*h12*h12;D[g22]=j*j*PS*h22*h22;D[C1]=l*l*PS*h11*h12;D[C2]=PS*h12*h22;D[ep_]=j*U*P0*(l*(a11*h11+a2*h12)+j*(a2*h12+a22*h22));D[th_]=j*ka0*T;
  D[W_]=j*qq*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22));D[tau_]=j*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22));D[h_]=j*PS*(l*(h11*h11+h12*h12)+j*(h12*h12+h22*h22));D[N_]=j*2/s*(y*y+a1*a1+2*a2*a2);D[w1_]=a1/s;D[w2_]=a2/s;D[ec_]=(1-j*j)/(1+j*j);D[X2_]=D[ec_]*x*x*l/s;D[ps_]=r*RA/c*(sc==1?1:o);D[rb_]=r/k*(sc==1?j:o*o*j);D[Rk_]=RA/k;D[G1_]=g/c;
  { double rh=sqrt(P0*s),w=ka*rh,psi_=P0/s; D[om_]=w;D[rh_]=rh;D[oa_]=w*a11;D[ob_]=w*a22;D[og_]=w*a2;D[t1_]=psi_*l*a11*h11;D[t2_]=psi_*j*a22*h22;D[t3_]=psi_*l*h11*a2;D[t4_]=psi_*l*h12*a22;D[t5_]=psi_*l*h12*a11;D[t6_]=psi_*j*h22*a2;D[t7_]=psi_*l*h12*a2;D[t8_]=psi_*l*h11*a22;D[t9_]=psi_*j*h22*a11;D[C3_]=psi_*h11*h22;D[HE_]=D[h_]-D[ep_]; { double cd_=C-j*j*DD,o2_=sc==1?1:om,p_v=sc==1?D[p_]:1; D[um_]=p_v*U-o2_*cd_;D[up_]=p_v*U+o2_*cd_;D[Ul_]=U;D[ve_]=2-e;D[ss_]=D[se_]-D[sk_];D[Dt_]=p_v*U*(D[um_]*D[up_]-4*j*j*o2_*o2_*b12*b21); }D[tf_]=j*(w*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22))+P0*(h12*l*C+h22*j*b12-h11*l*b21-h12*j*DD)); }
  { double b_=sqrt(a1*a1+a2*a2),cs=b_>0?a1/b_:1,sn=b_>0?a2/b_:0,S0=(1-j*j)/2,S1=(1+j*j)/2,jj=j*j,hq=jj*xs*(cs*h12-sn*(h11-h22)/2),hd=jj*xs*(cs*(h11-h22)/2+sn*h12),hs=jj*xs*(h11+h22),ip=(sc==1?Zc/D[p_]:Zc),w=D[om_],U2=U*U; D[ot_]=w*D[tau_];D[Bj_]=j*b_;D[cs_]=cs;D[sn_]=sn;D[hq_]=hq;D[hd_]=hd;D[hs_]=hs;D[HH_]=2*S1*hq-S0*sn*hs;D[Yj_]=ip*(sc==1?1:om)*D[HH_];D[kz_]=j*(2*x-k*s)*(2*x-k*s)/s;D[k0_]=2*k*k*S1+D[tau_]+12*k*x*j+D[kz_];D[xs_]=j*x/s;
    D[u1_]=ip*hq*hq;D[u2_]=ip*hq*hs;D[u3_]=ip*hq*hd;D[u4_]=ip*hs*hd;D[u5_]=ip*hs*hs;D[u6_]=ip*hd*hd;D[Ka_]=qq*a_*a_;D[Kb_]=qq*b_*b_;D[oA_]=w*a_;D[oB_]=w*b_;D[P1_]=jj*(D[th_]-D[W_]-U2*w*w*(a11*a11+a2*a2+jj*(a22*a22+a2*a2)));D[RH_]=S0*S0*sn*sn*(D[h_]+jj*D[v2_])+2*S1*D[u1_]-2*S0*sn*D[u2_]; } }
int main(int ac,char**av){
  if(av[1][0]=='P'){ vector<vector<double>> Q; FILE*f=fopen(av[2],"r"); while(f){ vector<double> q(15); int i=0; while(i<15&&fscanf(f,"%lf",&q[i])==1)i++; if(i<15)break; Q.push_back(q);} for(int sg=1;sg>=-1;sg-=2)for(int sc=1;sc<=2;sc++)for(int zc=1;zc<=2;zc++){ G.clear();R.clear();P.clear(); build(sg,sc,zc); vector<double> w(R.size(),0); int n=0; for(auto&q:Q){ if((q[0]>0)!=(sg>0))continue; n++; double D[VN]; letters(q.data(),sg,sc,zc,D); for(size_t i=0;i<R.size();i++){ double a=val(R[i].hi-1,D),b=mag(R[i].hi-1,D)+1e-300; if(R[i].ge)a=min(a,0.); w[i]=max(w[i],fabs(a)/b);} }
      printf("POINTS sign %+d s-chart %d Z-chart %d: %d points, relations with relative residual above 1e-6:",sg,sc,zc,n); int bad=0; for(size_t i=0;i<R.size();i++)if(w[i]>1e-6){printf(" %s(%d) %.1e",R[i].nm.c_str(),R[i].bit,w[i]);bad++;} printf(" | %d of %zu\n",bad,R.size()); } return 0; }
  if(av[1][0]=='A'){ if(fesetround(FE_UPWARD))return 1; srand(3); long bad=0,n=0; auto R1=[&]{ double u=(rand()/(double)RAND_MAX-.5)+(rand()/(double)RAND_MAX)*1e-9; return ldexp(u,rand()%20-10); };
    for(int q=0;q<1000000;q++){ volatile double a=R1(),b=R1(); if(a==0||b==0)continue; double x=a,y=b; Iv X1={-x,x},Y1={-y,y}; Iv m=mul(X1,Y1),d=dvd(X1,Y1),s=sqr(X1),w=add(X1,Y1); n++; bad+=!(fma(x,y,-m.h)<=0&&fma(-x,y,-m.n)<=0); bad+=!(fma(x,x,-s.h)<=0&&fma(-x,x,-s.n)<=0); if(y>0)bad+=!(fma(-d.h,y,x)<=0&&fma(-d.n,y,-x)<=0); else bad+=!(fma(d.h,y,-x)<=0&&fma(d.n,y,x)<=0); bad+=!(-w.n<=w.h&&(w.n+w.h)<=1e-15*(fabs(x)+fabs(y))+1e-300);
      double u=fabs(x),H=sqrt(u),nl=(-u)/sqrt(u); bad+=!(fma(-H,H,u)<=0&&fma(nl,nl,-u)<=0); }
    printf("ROUNDING self test: %ld samples, violations %ld\n",n,bad); return bad!=0; }
  if(av[1][0]=='K'){ MASK=strtoul(av[3],0,0); if(fesetround(FE_UPWARD))return 1; double wd=atof(av[4]); FILE*f=fopen(av[2],"r"); vector<vector<double>> Q; while(f){ vector<double> q(15); int i=0; while(i<15&&fscanf(f,"%lf",&q[i])==1)i++; if(i<15)break; Q.push_back(q);} int n=0,kept=0; for(int sg=1;sg>=-1;sg-=2)for(int sc=1;sc<=2;sc++)for(int zc=1;zc<=2;zc++){ G.clear();R.clear();P.clear();build(sg,sc,zc); Bx r0; start(r0,sg,sc,1e-3,1); for(int i=0;i<VN;i++)Wt[i]=1; for(auto&q:Q){ if((q[0]>0)!=(sg>0))continue; double D[VN]; letters(q.data(),sg,sc,zc,D); if((sc==1)!=(D[p_]<=1)||!(D[Zc_]<=1))continue; n++; Bx b; b.d=0; for(int i=0;i<VN;i++){double e=wd*(fabs(D[i])+1e-3); b.v[i]={-(D[i]-e),D[i]+e}; if(ac>5){b.v[i].n=min(b.v[i].n,r0.v[i].n);b.v[i].h=min(b.v[i].h,r0.v[i].h);}} bool ok=true; for(int i=0;i<VN;i++)ok=ok&&b.v[i].n+b.v[i].h>=0; for(int z=0;z<6&&ok;z++)ok=contract(b); kept+=ok; } }
    printf("CONTROL%s points %s mask %x box %g: tested %d kept %d\n",ac>5?" (inside the start box)":"",av[2],MASK,wd,n,kept); return 0; }
  if(av[1][0]=='S'){ Bx r; start(r,atoi(av[2]),atoi(av[3]),0,atof(av[4])); for(int i=0;i<VN;i++)if(r.v[i].n<INF||r.v[i].h<INF){string q=NM[i];for(char&c:q)if(c==' ')c='.';printf("START %s %.17g %.17g\n",q.c_str(),-r.v[i].n,r.v[i].h);} return 0; }      // the start box as it is used, for startbox.py
  int sg=atoi(av[1]),sc=atoi(av[2]),zc=atoi(av[3]); double k0=atof(av[4]),k1=atof(av[5]),cap=atof(av[6]); MASK=strtoul(av[7],0,0); if(fesetround(FE_UPWARD)){puts("no rounding control");return 1;} { volatile double a=1,b=3,m=-1; if(!(a/b>-(m/b))){puts("rounding is not upward");return 1;} }
  build(sg,sc,zc); Bx r;
  start(r,sg,sc,k0,k1);
  if(getenv("BOX")){ string q=getenv("BOX"); puts("TEST ONLY: letters restricted by BOX"); size_t i=0; while(i<q.size()){ size_t e=q.find(',',i); if(e==string::npos)e=q.size(); string w=q.substr(i,e-i); size_t c=w.find('='); double a,b; bool f=false; if(c!=string::npos&&sscanf(w.c_str()+c+1,"%lf:%lf",&a,&b)==2)for(int m=0;m<VN;m++)if(w.substr(0,c)==NM[m]){r.v[m].n=min(r.v[m].n,-a);r.v[m].h=min(r.v[m].h,b);f=true;} if(!f){puts("BOX: unknown letter");return 1;} i=e+1; } }
  if(getenv("JR")){ double a=0,b=1; if(sscanf(getenv("JR"),"%lf:%lf",&a,&b)==2){ r.v[j_].n=min(r.v[j_].n,-a); r.v[j_].h=min(r.v[j_].h,b); printf("(j restricted to %.17g:%.17g) ",a,b); } }
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; auto show=[&](const Bx&b){printf("   box:");for(int i=0;i<VN;i++)printf(" %s %.3g:%.3g",NM[i],-b.v[i].n,b.v[i].h);puts("");};
  char hd[200]; snprintf(hd,200,"scal sign %+d s-chart %d Z-chart %d |k| %.17g:%.17g mask %x",sg,sc,zc,k0,k1,MASK);
  if(getenv("CUT"))CUT=atof(getenv("CUT")); if(getenv("HCUT")){HC=atof(getenv("HCUT"));if(zc!=2){puts("HCUT only for Z-chart 2");return 1;}} if(getenv("LBCUT")){LBC=atof(getenv("LBCUT"));if(zc!=2){puts("LBCUT only for Z-chart 2");return 1;}} if(ac>8){ srand(atoi(av[8])); double tot=0;long np=0,st=0,bx=0;int md=0; while(el()<cap){ Bx b=r,p,q; double w=1,est=0; np++; while(true){est+=w;bx++; if(!contract(b))break; if((CUT>0&&incut(b,sc))||(LBC>0&&inlb(b,sc))||(HC>0&&inh(b,sc)))break; if(b.d>90||!split(b,p,q)){st++;if(st<4)show(b);break;} w*=2; b=(rand()&1024)?p:q;} md=max(md,b.d); tot+=est; } printf("SAMPLE %s: dives %ld estimated boxes %.3g stuck %ld depth %d, %.3g boxes/s\n",hd,np,tot/np,st,md,bx/el()); return 0; }
  if(getenv("CUT"))CUT=atof(getenv("CUT")); if(getenv("HCUT")){HC=atof(getenv("HCUT"));if(zc!=2){puts("HCUT only for Z-chart 2");return 1;}} if(getenv("LBCUT")){LBC=atof(getenv("LBCUT"));if(zc!=2){puts("LBCUT only for Z-chart 2");return 1;}} if(getenv("MAP")){ TOL=atof(getenv("MAP")); if(getenv("NT"))NT=atof(getenv("NT")); vector<Bx> S{r}; long n=0,cut=0,lf=0; vector<pair<vector<int>,pair<long,Bx>>> H; bool to=false; int id[]={U_,Cc,Dd,e_,be,al,ga,p12,p21};
    while(!S.empty()){ Bx b=S.back(),p,q; S.pop_back(); n++; if((n&255)==0&&el()>cap){to=true;break;} if(!contract(b))continue; auto nr=[&](int i){return -b.v[i].n>1-NT&&b.v[i].h<1+NT;}; if((NT>0&&nr(U_)&&nr(Cc)&&nr(Dd))||(CUT>0&&incut(b,sc))){cut++;continue;}
      if(b.d>120||!split(b,p,q)){ lf++; vector<int> k; for(int i:id)k.push_back((int)lround((b.v[i].h-b.v[i].n)*2)); bool f=false; for(auto&h:H)if(h.first==k){h.second.first++;for(int i=0;i<VN;i++){Iv&u=h.second.second.v[i];u.n=max(u.n,b.v[i].n);u.h=max(u.h,b.v[i].h);}f=true;break;} if(!f&&H.size()<400)H.push_back({k,{1,b}}); continue;} S.push_back(p);S.push_back(q); }
    printf("MAP %s tol %g cut %g: boxes %ld open %zu left %ld dropped %ld clusters %zu%s %.0f s\n",hd,TOL,NT,n,S.size(),lf,cut,H.size(),to?" TIME":"",el()); sort(H.begin(),H.end(),[](auto&a,auto&b){return a.second.first>b.second.first;}); for(size_t i=0;i<H.size()&&i<25;i++){printf("  #%ld",H[i].second.first);show(H[i].second.second);} return 0; }
  const long UM=getenv("UMAX")?atol(getenv("UMAX")):12;      // JR, PR: the caller must cover [0,1]
  if(getenv("CUT"))CUT=atof(getenv("CUT")); if(getenv("HCUT")){HC=atof(getenv("HCUT"));if(zc!=2){puts("HCUT only for Z-chart 2");return 1;}} if(getenv("LBCUT")){LBC=atof(getenv("LBCUT"));if(zc!=2){puts("LBCUT only for Z-chart 2");return 1;}} long cutn=0; vector<Bx> S{r}; long n=0,left=0; int md=0; bool to=false; Bx ex=r; while(!S.empty()){ Bx b=S.back(),p,q; S.pop_back(); n++; if((n&255)==0&&el()>cap){to=true;ex=b;break;} md=max(md,b.d); if(!contract(b))continue; if((CUT>0&&incut(b,sc))||(LBC>0&&inlb(b,sc))||(HC>0&&inh(b,sc))){cutn++;continue;} if(b.d>300||!split(b,p,q)){ex=b;printf("UNDECIDED BOX %ld depth %d",left+1,b.d);show(b);if(++left>=UM)break;continue;} S.push_back(p);S.push_back(q); }
  printf("%s %s cut %g: boxes %ld depth %d open %zu undecided %ld in the cut %ld -> %s %.1f s\n",to?"TIME":"RESULT",hd,CUT,n,md,S.size(),left,cutn,(!to&&!left&&S.empty())?"EMPTY":"not decided",el()); if(to||left)show(ex); }
