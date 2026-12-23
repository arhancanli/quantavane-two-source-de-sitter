// SECOND PROGRAM, new version: with all components of the B-field equation and the F4 Bianchi identity (bits 22, 23, 24).  Block sector of m_6, rk Q = 3, both signs of k, scaled letters that stay bounded for l -> infinity and for k -> 0 (k = 0 is allowed).  Written separately from hc.cpp / hcn.cpp:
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
#include <map>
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
enum{c_,j_,M_,p_,o_,o2_,nu_,Zc_,x_,y_,al,be,ga,U_,Cc,Dd,p12,p21,g_,T_v,Eh,e_,se_,kR_,sk_,rr_,v2_,R_,su_,mu_,q11,qb,q22,S1,S2,X11,X12,X22,g11,g12,g22,C1,C2,ep_,th_,W_,h_,tau_,N_,w1_,w2_,X2_,ec_,ps_,oa_,ob_,og_,om_,rh_,tf_,t1_,t2_,t3_,t4_,t5_,t6_,G1_,rb_,Rk_,t_,ca_,da_,ua_,H_,pi_,kp_,w0_,XY_,Y2_,VN};
static const char*NM[]={"|k|","j","M","s/l","o","o2","nu","Zc","x","y","alpha","beta","gamma","U","c","d","p12","p21","g^","T^","E^","e","se","kR","skR","rr","v2","R","su","mu","q11","qb","q22","S1","S2","X11","X12","X22","g11","g12","g22","C1","C2","etap^","theta^","W^","eta^","tau^","N^","a1/s","a2/s","X2","e_l","psi","w a11","w a22","w a2","w","rho","F4","t1","t2","t3","t4","t5","t6","G1","rb","R/k","t","|c~|","|d~|","|u~|","h","sqrt(s/l)","kappa","y/s","lxy/s","xy/(ls)"};
// graded expressions: sum over monomials t^a h^b of (number + formula); a relation is divided by the largest common monomial
typedef pair<int,int> Mo; static int ORD[VN],ORH[VN],HM=0,PM_=0; static int SC=1; struct GF{ map<Mo,F> e; map<Mo,double> c; }; static Mo operator+(Mo a,Mo b){return{a.first+b.first,a.second+b.second};}
static GF gc(double v){GF g;if(v!=0)g.c[Mo(0,0)]=v;return g;}
static void acc(GF&r,Mo n,F f,double s){ if(s!=1)f=s*f; auto it=r.e.find(n); if(it==r.e.end())r.e[n]=f; else it->second=it->second+f; } static void acn(GF&r,Mo n,double v){ r.c[n]+=v; if(r.c[n]==0)r.c.erase(n); }
static GF operator+(GF a,GF b){ for(auto&p:b.e)acc(a,p.first,p.second,1); for(auto&p:b.c)acn(a,p.first,p.second); return a; }
static GF operator-(GF a,GF b){ for(auto&p:b.e){auto it=a.e.find(p.first); if(it==a.e.end())a.e[p.first]=-1.*p.second; else it->second=it->second-p.second;} for(auto&p:b.c)acn(a,p.first,-p.second); return a; }
static GF operator*(GF a,GF b){ GF r; for(auto&p:a.e)for(auto&q:b.e)acc(r,p.first+q.first,p.second*q.second,1); for(auto&p:a.c)for(auto&q:b.e)acc(r,p.first+q.first,q.second,p.second); for(auto&p:a.e)for(auto&q:b.c)acc(r,p.first+q.first,p.second,q.second); for(auto&p:a.c)for(auto&q:b.c)acn(r,p.first+q.first,p.second*q.second); return r; }
static GF operator*(double c,GF a){return gc(c)*a;} static GF q2(GF a){ GF r; for(auto p=a.e.begin();p!=a.e.end();++p){acc(r,p->first+p->first,q2(p->second),1); for(auto q=next(p);q!=a.e.end();++q)acc(r,p->first+q->first,p->second*q->second,2); for(auto&q:a.c)acc(r,p->first+q.first,p->second,2*q.second);} for(auto p=a.c.begin();p!=a.c.end();++p){acn(r,p->first+p->first,p->second*p->second); for(auto q=next(p);q!=a.c.end();++q)acn(r,p->first+q->first,2*p->second*q->second);} return r; }
static GF gx(int i,double s=1){ GF g; F f=V(i); g.e[Mo(ORD[i],ORH[i])]=s==1?f:s*f; return g; }
static GF mono(int a,int b){GF g;g.e[Mo(a,b)]=cn(1);return g;} static GF GV0(int i){GF g;g.e[Mo(0,0)]=V(i);return g;} static GF GV(int i){ if(i==Cc||i==Dd)return gc(1)+gx(i,-1); if(i==U_&&SC==2)return gc(1)-gx(o2_)*gx(su_); if(PM_==2&&i==U_)return gc(1)-q2(gx(kp_))*GV0(su_); if(PM_==2&&(i==w1_||i==w2_))return gx(kp_)*gx(i); return gx(i); }
static F pw(int v,int n){ F f=V(v); if(n==1)return f; if(n%2==0){return n==2?q2(f):q2(pw(v,n/2));} return f*pw(v,n-1); }
static void rel(int bit,const char*nm,GF a,GF b,bool ge=false){ GF d=a-b; map<Mo,F> w; for(auto&p:d.e)w[p.first]=p.second; for(auto&p:d.c){auto it=w.find(p.first); if(it==w.end())w[p.first]=cn(p.second); else it->second=it->second+cn(p.second);} if(w.empty())return;
  int ma=99,mb=99; for(auto&p:w){ma=min(ma,p.first.first);mb=min(mb,p.first.second);} bool first=true; F r{0}; for(auto&p:w){ int x=p.first.first-ma,y=p.first.second-mb; F f=p.second; if(x&&y)f=(pw(t_,x)*pw(H_,y))*f; else if(x)f=pw(t_,x)*f; else if(y)f=pw(H_,y)*f; r=first?f:r+f; first=false; } int lo=G.size(); lay(r.i); R.push_back({lo,(int)G.size(),bit,ge,nm}); }
static void orders(int sc){ SC=sc; for(int i=0;i<VN;i++){ORD[i]=2;ORH[i]=0;} for(int i:{j_,p_,o_,o2_,Zc_,ps_,G1_,rb_,Rk_,ec_,t_,H_})ORD[i]=0; for(int i:{nu_,x_,y_,al,be,ga,p12,p21,X11,X12,X22,w1_,w2_,R_})ORD[i]=1; ORD[rr_]=sc==1?2:1; if(sc==1)ORD[U_]=ORD[w1_]=ORD[w2_]=0; for(int i:{pi_,kp_,w0_})ORD[i]=0; if(PM_==1){ORD[p_]=2;} for(int i:{oa_,ob_,og_})ORD[i]=1; ORD[om_]=ORD[rh_]=0;
  if(HM){ for(int i:{c_,j_,be,S2,C2,p21,X11,X12,w1_,ep_,sk_,rb_})ORH[i]=1; for(int i:{Zc_,q11,qb,S1,g22,Cc,su_,Eh,W_,h_,tau_,N_,X22,w2_})ORH[i]=2; if(sc==1)ORH[w1_]=ORH[w2_]=0; if(PM_==1)ORH[p_]=2; ORH[Rk_]=-1; ORH[kR_]=1; ORH[rr_]=1; ORH[Y2_]=2; ORH[ob_]=ORH[om_]=ORH[rh_]=-1; ORH[t1_]=ORH[t3_]=ORH[t5_]=1; ORH[t2_]=1; ORH[t6_]=2; } }
static void build(int sg,int sc,int zc){ orders(sc); auto v=[&](int i){return GV(i);}; double s=sg; GF one=gc(1); GF c=v(c_),j=v(j_),M=v(M_),x=v(x_),y=v(y_),a=v(al),b=v(be),g=v(ga),U=v(U_),C=v(Cc),D=v(Dd),P12=v(p12),P21=v(p21),gh=v(g_),T=v(T_v),E=v(Eh),e=v(e_),W=v(W_),h=v(h_),t=v(tau_),n=v(N_),ep=v(ep_),th=v(th_),su=v(su_),mu=v(mu_),kR=v(kR_),sk=v(sk_),se=v(se_),v2=v(v2_),rr=v(rr_);
  GF jj=q2(j),Z=v(Zc_); GF p=sc==1?v(p_):one, o2=sc==1?one:v(o2_), Q1=sc==1?M:v(nu_)*v(o2_), Q2=sc==1?M*v(p_):v(nu_); GF K=.5*(M*(one+jj)), k2=q2(c), kk=one+k2;
  auto zr=[&](int bit,const char*nm,GF lhs,GF rhs){ if(zc==1)rel(bit,nm,lhs,Z*rhs); else rel(bit,nm,Z*lhs,rhs); };       // lhs = Zc * rhs
  GF alj=.5*(jj*a+b), a1j=.5*(jj*a-b), yj=y*j, a2j=jj*g, fh=C+jj*D, Vv=one-e-kR, vv=q2(C)+q2(P21)+jj*(q2(D)+q2(P12)), G4=4*gh+T, u1=one-U;
  rel(0,"c=Mj",c,M*j); rel(0,"alpha",a,x+y); rel(0,"beta",b,x-y); if(sc==2){rel(0,"o2",v(o2_),q2(v(o_)));rel(0,"M=nu o",M,v(nu_)*v(o_));}
  rel(0,"mu",mu,sc==1?q2(M)*v(p_):q2(v(nu_))); rel(0,"su",sc==1?su:o2*su,sc==1?v(p_)*u1:u1); rel(0,"ec",v(ec_)*(one+jj),one-jj);
  rel(0,"w1",p*v(w1_),o2*a1j); rel(0,"w2",p*v(w2_),o2*a2j); rel(0,"X2",p*v(X2_),o2*(v(ec_)*q2(x)));
  rel(0,"N",p*n,2*(o2*(q2(yj)+q2(a1j)+2*q2(a2j)))); rel(0,"tau",t,q2(b)+jj*(q2(a)+q2(g))+q2(jj*g)); rel(0,"W",W,v(q11)+v(qb)+jj*(v(q22)+v(qb))); rel(0,"h",h,v(g22)+jj*(v(g11)+v(g12))+q2(jj)*v(g12));
  zr(0,"e",e,o2*E); zr(0,"se",se,p*E); zr(0,"v2",v2,q2(rr)); zr(0,"kR",s*kR,Q1*(jj*rr)); zr(0,"skR",s*sk,Q2*(jj*rr)); zr(0,"R",v(R_),(sc==1?j:v(o_)*j)*rr); rel(0,"rr",s*rr,Q1*fh-Q2*U);
  rel(1,"q11be",v(q11)*q2(b),q2(jj)*(v(q22)*q2(a))); rel(1,"qbbe",v(qb)*q2(b),q2(jj)*(v(q22)*q2(g))); rel(1,"q11ga",v(q11)*q2(g),v(qb)*q2(a));
  rel(2,"V",E*(gc(2)-e),jj*(v2+6*gh+T)+h+W); rel(3,"I",su*(one+U)+mu*jj,jj*(2*gh+T)+W+h+2*n); rel(4,"X",jj*T+t+h+2*n+4*alj+4*s*(M*(jj*x)),4*(jj*gh));
  rel(5,"A",mu+v2+4*s*(M*x)+2*(M*K),2*gh+2*s*M); GF mn=sc==1?M:v(nu_), rbb=v(rb_); rel(0,"rb",rbb,sc==1?fh-v(p_)*U:v(o2_)*fh-U); rel(0,"rr2",s*rr,mn*rbb); zr(5,"psi",v(ps_),mn*q2(rbb)); rel(5,"psiM",sc==1?M*v(ps_):M*v(ps_),sc==1?v2:v(o_)*v2);          // ps = psi (s<=l) or o psi (s>=l), psi = r r_abs/|k|: regular at k = 0
  GF Rk=v(Rk_); zr(0,"Rk",Rk,rbb); rel(0,"R=kRk",s*v(R_),c*Rk); rel(0,"kR=k*R",s*kR,c*v(R_)); rel(0,"sk2",sk,mu*(jj*Rk)); rel(0,"ERk",E*Rk,e*fh-U*se);                       // R/k = P (f - s U)
  rel(0,"se2",o2*se,p*e); rel(0,"sk3",o2*sk,p*kR);
  if(zc==1)rel(12,"CS",p*(Z*(h*(t*q2(U)))),q2(ep),true); else rel(12,"CS",p*(h*(t*q2(U))),Z*q2(ep),true);                                                                   // eta'^2 <= P s U^2 eta tau
  rel(21,"CS2",p*(e*((gc(2)-e)*(t*q2(U)))),o2*q2(ep),true);                                                                                     // bit 21: needs L >= 0.  The same with eta <= E(2-e): no Zc
  rel(15,"SbR",su*u1+mu*jj+E+2*(jj*gh),2*(U*sk)+E*Rk+jj*v2+2*(h-ep+n)); rel(13,"U+Phi",fh*(e+kR)+U*(se-sk)+h+W,2*th+E+jj*G4);
  rel(5,"G1",M*v(G1_),gh); if(sc==1)rel(5,"A/k",M*v(p_)+v(ps_)+4*s*x,2*v(G1_)+2*(gc(s)-K)); else rel(5,"A/k",v(nu_)+v(ps_)+4*s*(v(o_)*x),v(o_)*(2*v(G1_)+2*(gc(s)-K)));
  rel(6,"r",C+D,2*Vv); rel(6,"E",U*su+fh-vv,E+jj*G4+W); rel(7,"D",(one+jj)*kk,4*s*(M*jj)+2*(jj*G4)+vv+t+h+W);
  GF D3=su*u1+q2(one-C)+q2(P21)+jj*(q2(one-D)+q2(P12)); rel(8,"C",2*s*(M*jj)-4*alj,jj*(2*gh+T)+W+D3+E*e); rel(8,"S2",4*(jj*gh)+W+D3+E*e+mu*jj+2*(M*(jj*K))+jj*v2,4*s*(M*jj)+h+2*n+t);
  GF lY=4*s*(M*y), X4=4*v(X2_); GF xw=x*v(w1_);                                                                       // l Y = 4(k l y + e x^2 l/s + 2 x (a1/s)/(1+j^2))
  GF ra=kk-(2*s*M+G4+lY+q2(a)+q2(g)+v(q22)+v(qb)+v(g11)+v(g12)+q2(D)+q2(P12)); rel(9,"(a)",(one+jj)*(ra-X4),8*xw);
  GF rb=kk-(jj*(2*s*M+G4-lY)+q2(b)+q2(jj*g)+v(q11)+v(qb)+v(g22)+q2(jj)*v(g12)+q2(C)+q2(P21)); rel(10,"(b)",(one+jj)*(rb+jj*X4)+8*(jj*xw),gc(0));
  rel(11,"(c)",kk,jj*(2*s*M+G4)+4*(a1j+alj*v(w1_))+jj*q2(a)+q2(jj*g)+v(qb)+jj*v(q22)+jj*(v(g11)+jj*v(g12))+q2(C)+jj*q2(P12));
  rel(11,"(d)",jj*kk+4*(a1j+alj*v(w1_)),jj*(2*s*M+G4)+jj*q2(g)+q2(b)+v(q11)+jj*v(qb)+v(g22)+jj*v(g12)+q2(P21)+jj*q2(D));
  rel(12,"U",U*(se-sk-su)+ep,th-W); rel(13,"Phi",vv-fh*Vv+h-ep,th-W); rel(14,"th",q2(th)*t,q2(jj*T)*W); rel(15,"Sb",su*u1+mu*jj+E+2*(jj*gh)+U*se,2*(U*sk)+e*fh+jj*v2+2*(h-ep+n));
  GF cd=C-jj*D; rel(16,"X11",v(X11),(p*U-o2*cd)*a-2*(o2*(jj*(P12*g)))); rel(16,"X22",v(X22),(p*U+o2*cd)*b-2*(o2*(jj*(P21*g)))); rel(16,"X12",v(X12),p*(U*g)-o2*(P12*b+P21*a));
  zr(16,"g11",p*v(g11),q2(v(X11))); zr(16,"g12",p*v(g12),q2(v(X12))); zr(16,"g22",p*v(g22),q2(v(X22))); zr(16,"C1",p*v(C1),v(X11)*v(X12)); zr(16,"C2",p*v(C2),v(X22)*v(X12)); zr(16,"etap",ep,U*(b*v(X22)+jj*(a*v(X11)+g*v(X12))+q2(jj)*(g*v(X12))));
  rel(17,"S1",q2(v(S1)),v(q11)*v(qb)); rel(17,"S2",q2(v(S2)),v(q22)*v(qb)); rel(17,"S1a",v(S1)*g,v(qb)*a); rel(17,"S2a",jj*(v(S2)*g),v(qb)*b);
  rel(18,"(e)",C*P21+jj*(D*P12)+4*(jj*g)+4*(alj*v(w2_))+2*(jj*(g*x))+jj*(v(C1)+v(C2)),v(S1)+jj*v(S2));
  rel(19,"M0off",4*s*(M*(jj*g))+4*(x*v(w2_))+2*(alj*g)+jj*v(C1)+v(C2),v(S1)+v(S2)+C*P12+D*P21);
  // B-field equation, components not contained in r, U, Phi, and the Bianchi identity of F4.  w = kappa sqrt(P s), rho = sqrt(P s), t1..t6 = products (P/s) A A H.  The sign of the Bianchi identity depends on the orientation (gamma >= 0 is a choice), so its square is used.
  GF oa=v(oa_),ob=v(ob_),og=v(og_),om=v(om_),rh=v(rh_),tf=v(tf_); zr(22,"oa2",q2(oa),p*v(q11)); zr(22,"ob2",q2(ob),p*v(q22)); zr(22,"og2",q2(og),p*v(qb)); rel(22,"oag",oa*g,og*a); rel(22,"obg",ob*(jj*g),og*b); rel(22,"om11",oa,om*(j*a)); rel(22,"om22",j*ob,om*b); rel(22,"om12",og,om*(j*g)); zr(22,"rho2",q2(rh),p);
  zr(22,"t1",p*v(t1_),o2*(jj*(a*v(X11)))); zr(22,"t2",p*v(t2_),o2*(b*v(X22))); zr(22,"t3",p*v(t3_),o2*(jj*(g*v(X11)))); zr(22,"t4",p*v(t4_),o2*(b*v(X12))); zr(22,"t5",p*v(t5_),o2*(jj*(a*v(X12)))); zr(22,"t6",p*v(t6_),o2*(jj*(g*v(X22))));
  rel(22,"Bd",.5*(C-D),v(t1_)-v(t2_)+U*og); rel(22,"B12",P12,2*v(t3_)+(one+jj)*v(t4_)+U*ob); rel(22,"B21",P21+U*oa,(one+jj)*v(t5_)+2*v(t6_));
  zr(23,"F4",tf-om*t,j*(v(X12)*cd+v(X22)*P12-v(X11)*P21)); rel(23,"F4T",q2(tf),q2(rh*(jj*T))); zr(23,"F4th",om*tf,p*th);
  rel(24,"e-m",P21*(C-D)-P12*cd+4*(jj*g)+4*(alj*v(w2_))+2*(jj*(g*x))+jj*(v(C1)+v(C2))+4*s*(M*(jj*g))+4*(x*v(w2_))+2*(alj*g)+jj*v(C1)+v(C2),2*v(S1)+(one+jj)*v(S2));        // (e) minus M0off: near l = 1 it gives gamma without the large terms
  rel(24,"C1C1",q2(v(C1)),v(g11)*v(g12)); rel(24,"C2C2",q2(v(C2)),v(g22)*v(g12));
  if(sg>0){ rel(20,"ThD1",gc(.4000001)+c,K,true); rel(20,"ThD2",gc(2)+c,3*K,true); } else rel(20,"ThE",gc(.4000001),K,true);  if(PM_==2){ int b=HM?1:0; GF pi=gx(pi_); rel(0,"pi",p,q2(pi)); rel(0,"pi kp",pi*gx(kp_),mono(1,b)); rel(0,"w1h",mono(1,b)*(pi*gx(w1_)),a1j); rel(0,"w2h",mono(1,b)*(pi*gx(w2_)),a2j); rel(0,"w0h",mono(1,b)*(pi*gx(w0_)),yj); rel(0,"Nh",n,2*(mono(2,2*b)*(q2(gx(w0_))+q2(gx(w1_))+2*q2(gx(w2_))))); }
  if(PM_==1){ rel(0,"w0h",p*gx(w0_),yj); rel(0,"Nh",n,2*(p*(q2(gx(w0_))+q2(v(w1_))+2*q2(v(w2_))))); }
  if(PM_){ rel(9,"(a')",ra,4*gx(XY_)); rel(10,"(b')",rb+4*gx(Y2_),gc(0)); rel(0,"Y2",gx(Y2_),jj*gx(XY_)); GF W0=gx(w0_),W1=gx(w1_); F e0=V(ec_); GF ee; ee.e[Mo(0,0)]=e0; int b=HM?1:0;        // l x y/s: from y = s (y/s) and e_l x = y-2 a1/(l+1/l)
    rel(24,"XYdef",p*gx(XY_),x*y);
    rel(0,"XYsq",ee*(q2(one+jj)*gx(XY_))+(PM_==1?p*q2(W1):mono(2,2*b)*q2(W1)),gc(0),true);      // e_l l x y/s >= -s (a1/s)^2 j/(1+j^2)^2: square completed
    if(PM_==1)rel(0,"XYp",(one+jj)*(ee*gx(Y2_)),p*(W0*((one+jj)*W0-2*(j*W1)))); else rel(0,"XYp",(one+jj)*(ee*gx(Y2_)),mono(2,2*b)*(W0*((one+jj)*W0-2*(j*W1)))); }
  rel(21,"R2",e*(gc(2)-e),q2(v(R_)),true);
  { F H2=q2(V(H_)); auto hh=[&](F a){return HM?H2*a:a;}; F ps=V(PM_==1?p_:M_); F sum=2.*V(M_)+4.*V(g_)+V(T_v)+q2(V(al))+q2(V(ga))+V(q22)+V(g11)+V(g12)+q2(V(p12))+V(da_)+hh(q2(V(be))+V(q11)+V(qb)+V(g22)+q2(V(p21))+V(ca_)+V(ua_)); auto r0=[&](const char*nm,F a){int lo=G.size();lay(a.i);R.push_back({lo,(int)G.size(),0,false,nm});}; r0("norm",(PM_==1&&!HM?sum+ps:sum)-cn(1));
    if(HM)r0("norm2",q2(V(j_))+V(Zc_)+q2(V(be))+V(q11)+V(qb)+V(g22)+q2(V(p21))+V(ca_)+V(ua_)+(PM_==1?1.*ps:0.*V(M_))-cn(1)); r0("ca",q2(V(ca_))-q2(V(Cc))); r0("da",q2(V(da_))-q2(V(Dd))); int uu=su_; r0("ua",q2(V(ua_))-q2(V(uu))); } }
static Iv z[4096];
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
static void start(Bx&r,int sg,int sc,double k0,double k1){ r.d=0; for(int i=0;i<VN;i++){r.v[i]={INF,INF};Wt[i]=0;} auto set=[&](int i,double l,double h,double w){r.v[i]={-l,h};Wt[i]=w;};   // here k0,k1 = range of t
  set(t_,k0,k1,1/k1); set(c_,0,.5,0); set(j_,0,1,1.5); set(M_,0,.5,2); if(sc==1)set(p_,0,1,1.5); else {set(o_,0,1,1.5);set(o2_,0,1,0);set(nu_,0,3,.7);} set(Zc_,0,1,1.2); set(x_,-1,1,1);set(y_,-1,1,1);set(al,-1,1,.7);set(be,-1,1,1);set(ga,0,1,1);set(Cc,-1,1,1);set(Dd,-1,1,1);if(sc==1){set(U_,-1.42,1.42,1);set(w1_,-.75,.75,.5);set(w2_,0,.75,.5); if(PM_==1){set(p_,0,.5000001,1.5);set(w0_,-.75,.75,.5);} if(PM_==2){set(p_,0,1,0);set(pi_,0,1,1.5);set(kp_,0,1,1);set(U_,-1.42,1.42,.5);set(w0_,-INF,INF,0);set(w1_,-INF,INF,0);set(w2_,0,INF,0);}} set(su_,-1,1,1); for(int i:{p12,p21})set(i,-1,1,1);
  set(g_,0,.25,3);set(T_v,0,1,1);set(e_,0,3,.7);set(R_,-3,3,.5);for(int i:{q11,qb,q22,g11,g12,g22})set(i,0,1,.8);for(int i:{ca_,da_,ua_})set(i,0,1,0);for(int i:{Eh,W_,h_,tau_,N_,X2_,ps_,G1_,mu_,v2_})set(i,0,INF,0);set(ec_,0,1,0); if(HM){ double h0=getenv("H0")?atof(getenv("H0")):.3; set(H_,0,h0,1.5/h0); for(int i:{c_,rr_})set(i,0,INF,0); r.v[rr_]={INF,INF}; } }
static double sq1(Iv a){return max(pp(a.n,a.n),pp(a.h,a.h));} static double ab(Iv a){return max(a.n,a.h);}
static bool incut(const Bx&b,int sc){ if(HM)return false; const Iv*v=b.v; double S=sq1(v[j_])+v[Zc_].h+sq1(v[be])+v[q11].h+v[qb].h+v[g22].h+sq1(v[p21])+v[ca_].h+v[ua_].h; return S<=CUT*CUT*(1-1e-12); }   // the corner l, Zc -> infinity, covered by the second blow-up (H2=1, H0=CUT); Z-chart 2 only
//CUTEND
static double val(int i,const double*D){ const Nd&q=G[i]; switch(q.op){case 'v':return D[q.a];case 'c':return q.c;case '+':return val(q.a,D)+val(q.b,D);case '-':return val(q.a,D)-val(q.b,D);case '*':return val(q.a,D)*val(q.b,D);default:{double t=val(q.a,D);return t*t;}} }
static double mag(int i,const double*D){ const Nd&q=G[i]; switch(q.op){case 'v':return fabs(D[q.a]);case 'c':return fabs(q.c);case '+':case '-':return mag(q.a,D)+mag(q.b,D);case '*':return mag(q.a,D)*mag(q.b,D);default:{double t=mag(q.a,D);return t*t;}} }
static void letters(const double*q,int sg,int sc,int zc,double*D){       // from the 15 numbers of a point (units F0 = 1, not divided by P)
  double k=q[0],S=q[1],P0=q[3],l=S+sqrt(S*S-1),j=1/l,s=q[2]/P0,g=q[4]/P0,T=q[5]/P0,a_=q[6]/P0,x=q[7]/P0,a2=q[8]/P0,ka=q[9],U=q[10],C=q[11]+q[12],DD=q[11]-q[12],b12=q[13]+q[14],b21=q[13]-q[14]; double ka0=ka; if(a2<0){a2=-a2;b12=-b12;b21=-b21;ka=-ka;} double sh=(l-j)/2,a1=(x-S*a_)/sh,y=S*a1+sh*a_,c=fabs(k),a11=a_+a1,a22=a_-a1,f=l*C+j*DD,r=k*(f-s*U),RA=P0*r,H=(C+DD)/2+k*RA,qq=ka*ka,om=l/s,o=sqrt(om),h11=(s*U-l*C+j*DD)*a11-2*b12*j*a2,h22=(s*U+l*C-j*DD)*a22-2*l*b21*a2,h12=s*U*a2-b12*j*a22-l*b21*a11,PS=P0/s;
  double e=1-H,E=e/P0,ez=sc==1?1:om,Zc=sc==1?P0*l:P0*s,xs=sc==1?1:om; D[c_]=c;D[j_]=j;D[M_]=c*l;D[p_]=s/l;D[o_]=o;D[o2_]=om;D[nu_]=c*sqrt(s*l);D[Zc_]=zc==1?Zc:1/Zc;D[x_]=x;D[y_]=y;D[al]=l*a11;D[be]=a22*j;D[ga]=l*a2;D[U_]=U;D[Cc]=C;D[Dd]=DD;D[p12]=b12;D[p21]=b21;D[g_]=l*g;D[T_v]=l*T;D[Eh]=E*j;D[e_]=e;D[se_]=s*j*e;D[kR_]=k*RA;D[sk_]=s*j*k*RA;D[rr_]=sc==1?r:r*o;D[v2_]=r*RA*l;D[R_]=RA;D[su_]=s*j*(1-U);D[mu_]=c*c*s*l;
  D[q11]=qq*a11*a11;D[qb]=qq*a2*a2;D[q22]=qq*a22*a22;D[S1]=qq*a2*a11;D[S2]=qq*a2*a22;D[X11]=h11*xs;D[X12]=h12*xs;D[X22]=h22*j*j*xs;D[g11]=l*l*PS*h11*h11;D[g12]=l*l*PS*h12*h12;D[g22]=j*j*PS*h22*h22;D[C1]=l*l*PS*h11*h12;D[C2]=PS*h12*h22;D[ep_]=j*U*P0*(l*(a11*h11+a2*h12)+j*(a2*h12+a22*h22));D[th_]=j*ka0*T;
  D[W_]=j*qq*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22));D[tau_]=j*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22));D[h_]=j*PS*(l*(h11*h11+h12*h12)+j*(h12*h12+h22*h22));D[N_]=j*2/s*(y*y+a1*a1+2*a2*a2);D[w1_]=a1/s;D[w2_]=a2/s;D[ec_]=(1-j*j)/(1+j*j);D[X2_]=D[ec_]*x*x*l/s;D[ps_]=r*RA/c*(sc==1?1:o);D[rb_]=r/k*(sc==1?j:o*o*j);D[Rk_]=RA/k;D[G1_]=g/c;
  { double rh=sqrt(P0*s),w=ka*rh,psi_=P0/s; D[om_]=w;D[rh_]=rh;D[oa_]=w*a11;D[ob_]=w*a22;D[og_]=w*a2;D[t1_]=psi_*l*a11*h11;D[t2_]=psi_*j*a22*h22;D[t3_]=psi_*l*h11*a2;D[t4_]=psi_*l*h12*a22;D[t5_]=psi_*l*h12*a11;D[t6_]=psi_*j*h22*a2;D[tf_]=j*(w*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22))+P0*(h12*l*C+h22*j*b12-h11*l*b21-h12*j*DD)); } }
static void scale(double*D,int sc){ double c1=1-D[Cc],d1=1-D[Dd],u=D[su_]; double p0=D[p_],j0=D[j_],XYr=D[x_]*D[y_]/p0; double S=(PM_==1&&!HM?p0:0)+2*D[M_]+4*fabs(D[g_])+D[T_v]+D[al]*D[al]+D[be]*D[be]+D[ga]*D[ga]+D[q11]+D[q22]+D[qb]+D[g11]+D[g12]+D[g22]+D[p12]*D[p12]+D[p21]*D[p21]+fabs(c1)+fabs(d1)+fabs(u),t=sqrt(S); for(int i=0;i<VN;i++)if(ORD[i])D[i]/=pow(t,ORD[i]); D[t_]=t; D[Cc]=c1/S;D[Dd]=d1/S;D[XY_]=XYr/S;D[Y2_]=XYr*j0*j0/S;D[ca_]=fabs(c1)/S;D[da_]=fabs(d1)/S;D[ua_]=fabs(u)/S; if(HM){ double S2_=D[j_]*D[j_]+D[Zc_]+D[be]*D[be]+D[q11]+D[qb]+D[g22]+D[p21]*D[p21]+D[ca_]+D[ua_]+(PM_==1?D[p_]:0),h=sqrt(S2_); for(int i=0;i<VN;i++)if(ORH[i])D[i]/=pow(h,ORH[i]); D[H_]=h; D[ca_]/=S2_; D[ua_]/=S2_; } if(PM_==2){ double e=D[t_]*(HM?D[H_]:1),pi=sqrt(D[p_]); D[pi_]=pi;D[kp_]=e/pi;D[w0_]=D[y_]*D[j_]*(HM?D[H_]:1)*D[t_]/D[p_]/D[kp_];D[w1_]/=D[kp_];D[w2_]/=D[kp_]; } if(PM_==1)D[w0_]=D[y_]*D[t_]*D[j_]*(HM?D[H_]:1)/p0; }
int main(int ac,char**av){ HM=getenv("H2")!=nullptr; if(getenv("PS"))PM_=atoi(getenv("PS"));
  if(av[1][0]=='P'){ vector<vector<double>> Q; FILE*f=fopen(av[2],"r"); while(f){ vector<double> q(15); int i=0; while(i<15&&fscanf(f,"%lf",&q[i])==1)i++; if(i<15)break; Q.push_back(q);} for(int sg=1;sg>=-1;sg-=2)for(int sc=1;sc<=(PM_?1:2);sc++)for(int zc=1;zc<=2;zc++){ G.clear();R.clear();P.clear(); build(sg,sc,zc); vector<double> w(R.size(),0); int n=0; for(auto&q:Q){ if((q[0]>0)!=(sg>0))continue; n++; double D[VN]; letters(q.data(),sg,sc,zc,D); scale(D,sc); for(size_t i=0;i<R.size();i++){ double a=val(R[i].hi-1,D),b=mag(R[i].hi-1,D)+1e-300; if(R[i].ge)a=min(a,0.); w[i]=max(w[i],fabs(a)/b);} }
      printf("POINTS sign %+d s-chart %d Z-chart %d: %d points, relations with relative residual above 1e-6:",sg,sc,zc,n); int bad=0; for(size_t i=0;i<R.size();i++)if(w[i]>1e-6){printf(" %s(%d) %.1e",R[i].nm.c_str(),R[i].bit,w[i]);bad++;} printf(" | %d of %zu\n",bad,R.size()); } return 0; }
  if(av[1][0]=='A'){ if(fesetround(FE_UPWARD))return 1; srand(3); long bad=0,n=0; auto R1=[&]{ double u=(rand()/(double)RAND_MAX-.5)+(rand()/(double)RAND_MAX)*1e-9; return ldexp(u,rand()%20-10); };
    for(int q=0;q<1000000;q++){ volatile double a=R1(),b=R1(); if(a==0||b==0)continue; double x=a,y=b; Iv X1={-x,x},Y1={-y,y}; Iv m=mul(X1,Y1),d=dvd(X1,Y1),s=sqr(X1),w=add(X1,Y1); n++; bad+=!(fma(x,y,-m.h)<=0&&fma(-x,y,-m.n)<=0); bad+=!(fma(x,x,-s.h)<=0&&fma(-x,x,-s.n)<=0); if(y>0)bad+=!(fma(-d.h,y,x)<=0&&fma(-d.n,y,-x)<=0); else bad+=!(fma(d.h,y,-x)<=0&&fma(d.n,y,x)<=0); bad+=!(-w.n<=w.h&&(w.n+w.h)<=1e-15*(fabs(x)+fabs(y))+1e-300);
      double u=fabs(x),H=sqrt(u),nl=(-u)/sqrt(u); bad+=!(fma(-H,H,u)<=0&&fma(nl,nl,-u)<=0); }
    printf("ROUNDING self test: %ld samples, violations %ld\n",n,bad); return bad!=0; }
  if(av[1][0]=='K'){ MASK=strtoul(av[3],0,0); if(fesetround(FE_UPWARD))return 1; double wd=atof(av[4]); FILE*f=fopen(av[2],"r"); vector<vector<double>> Q; while(f){ vector<double> q(15); int i=0; while(i<15&&fscanf(f,"%lf",&q[i])==1)i++; if(i<15)break; Q.push_back(q);} int n=0,kept=0; for(int sg=1;sg>=-1;sg-=2)for(int sc=1;sc<=(PM_?1:2);sc++)for(int zc=1;zc<=2;zc++){ G.clear();R.clear();P.clear();build(sg,sc,zc); Bx r0; start(r0,sg,sc,1e-3,1); for(int i=0;i<VN;i++)Wt[i]=1; for(auto&q:Q){ if((q[0]>0)!=(sg>0))continue; double D[VN]; letters(q.data(),sg,sc,zc,D); scale(D,sc); if((sc==1)!=(D[p_]<=1)||!(D[Zc_]<=1))continue; n++; Bx b; b.d=0; for(int i=0;i<VN;i++){double e=wd*(fabs(D[i])+1e-3); b.v[i]={-(D[i]-e),D[i]+e}; if(ac>5){b.v[i].n=min(b.v[i].n,r0.v[i].n);b.v[i].h=min(b.v[i].h,r0.v[i].h);}} bool ok=true; for(int i=0;i<VN;i++)ok=ok&&b.v[i].n+b.v[i].h>=0; for(int z=0;z<6&&ok;z++)ok=contract(b); kept+=ok; } }
    printf("CONTROL%s points %s mask %x box %g: tested %d kept %d\n",ac>5?" (inside the start box)":"",av[2],MASK,wd,n,kept); return 0; }
  int sg=atoi(av[1]),sc=atoi(av[2]),zc=atoi(av[3]); double k0=atof(av[4]),k1=atof(av[5]),cap=atof(av[6]); MASK=strtoul(av[7],0,0); if(fesetround(FE_UPWARD)){puts("no rounding control");return 1;} { volatile double a=1,b=3,m=-1; if(!(a/b>-(m/b))){puts("rounding is not upward");return 1;} }
  build(sg,sc,zc); Bx r;
  start(r,sg,sc,k0,k1);
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; auto show=[&](const Bx&b){printf("   box:");for(int i=0;i<VN;i++)printf(" %s %.3g:%.3g",NM[i],-b.v[i].n,b.v[i].h);puts("");};
  char hd[200]; snprintf(hd,200,"nil sign %+d s-chart %d Z-chart %d t %.17g:%.17g mask %x",sg,sc,zc,k0,k1,MASK);
  if(getenv("CUT"))CUT=atof(getenv("CUT")); if(ac>8){ srand(atoi(av[8])); double tot=0;long np=0,st=0,bx=0;int md=0; while(el()<cap){ Bx b=r,p,q; double w=1,est=0; np++; while(true){est+=w;bx++; if(!contract(b))break; if(CUT>0&&incut(b,sc))break; if(b.d>90||!split(b,p,q)){st++;if(st<4)show(b);break;} w*=2; b=(rand()&1024)?p:q;} md=max(md,b.d); tot+=est; } printf("SAMPLE %s: dives %ld estimated boxes %.3g stuck %ld depth %d, %.3g boxes/s\n",hd,np,tot/np,st,md,bx/el()); return 0; }
  if(getenv("CUT"))CUT=atof(getenv("CUT")); if(getenv("MAP")){ TOL=atof(getenv("MAP")); if(getenv("NT"))NT=atof(getenv("NT")); vector<Bx> S{r}; long n=0,cut=0,lf=0; vector<pair<vector<int>,pair<long,Bx>>> H; bool to=false; int id[]={U_,Cc,Dd,e_,be,al,ga,p12,p21};
    while(!S.empty()){ Bx b=S.back(),p,q; S.pop_back(); n++; if((n&255)==0&&el()>cap){to=true;break;} if(!contract(b))continue; auto nr=[&](int i){return -b.v[i].n>1-NT&&b.v[i].h<1+NT;}; if((NT>0&&nr(U_)&&nr(Cc)&&nr(Dd))||(CUT>0&&incut(b,sc))){cut++;continue;}
      if(b.d>120||!split(b,p,q)){ lf++; vector<int> k; for(int i:id)k.push_back((int)lround((b.v[i].h-b.v[i].n)*2)); bool f=false; for(auto&h:H)if(h.first==k){h.second.first++;for(int i=0;i<VN;i++){Iv&u=h.second.second.v[i];u.n=max(u.n,b.v[i].n);u.h=max(u.h,b.v[i].h);}f=true;break;} if(!f&&H.size()<400)H.push_back({k,{1,b}}); continue;} S.push_back(p);S.push_back(q); }
    printf("MAP %s tol %g cut %g: boxes %ld open %zu left %ld dropped %ld clusters %zu%s %.0f s\n",hd,TOL,NT,n,S.size(),lf,cut,H.size(),to?" TIME":"",el()); sort(H.begin(),H.end(),[](auto&a,auto&b){return a.second.first>b.second.first;}); for(size_t i=0;i<H.size()&&i<25;i++){printf("  #%ld",H[i].second.first);show(H[i].second.second);} return 0; }
  const long UM=getenv("UMAX")?atol(getenv("UMAX")):12; if(getenv("JR")){ double a=0,b=1; if(sscanf(getenv("JR"),"%lf:%lf",&a,&b)==2){ r.v[j_].n=min(r.v[j_].n,-a); r.v[j_].h=min(r.v[j_].h,b); printf("(j restricted to %.17g:%.17g) ",a,b); } }      // the caller must cover [0,1]
  if(getenv("CUT"))CUT=atof(getenv("CUT")); long cutn=0; vector<Bx> S{r}; long n=0,left=0; int md=0; bool to=false; Bx ex=r; while(!S.empty()){ Bx b=S.back(),p,q; S.pop_back(); n++; if((n&255)==0&&el()>cap){to=true;ex=b;break;} md=max(md,b.d); if(!contract(b))continue; if(CUT>0&&incut(b,sc)){cutn++;continue;} if(b.d>300||!split(b,p,q)){ex=b;printf("UNDECIDED BOX %ld depth %d",left+1,b.d);show(b);if(++left>=UM)break;continue;} S.push_back(p);S.push_back(q); }
  printf("%s %s cut %g: boxes %ld depth %d open %zu undecided %ld in the cut %ld -> %s %.1f s\n",to?"TIME":"RESULT",hd,CUT,n,md,S.size(),left,cutn,(!to&&!left&&S.empty())?"EMPTY":"not decided",el()); if(to||left)show(ex); }
