// PROGRAM TWO, inner charts (new in part 50).  Block sector of m_6, rk Q = 3, both signs of k.  The neighbourhood Sigma <= t1^2 of the solutions with Q = 0, and (LB) the neighbourhood of the end l -> infinity, s/l -> 1, a22/l -> -1, U, c -> 0.
// Every letter is (its order: a product of powers of the scale letters) x (a number that stays bounded).  Scale letters: t = Sigma^(1/2); h (H2=1); pi = (s/l)^(1/2); kp = T/pi; beta, q (BM=1).  T = t (T = t h with H2=1).
//   The relations are written once, as polynomials; the program divides each of them by the largest common monomial, and uses T = pi kp (or T = pi beta q, or T = beta q) to do so.
// CHARTS      s >= l: no option (j <= 1/2), BM=1: B >= T^2, B = beta^2 q (j >= 1/2), BM=2: B <= T^2 (j >= 1/2), H2=1.      B = (j/2) x difference of the eigenvalues of Q2.
//             s <= l: PS=1: s/l <= Sigma (s/l <= T^2 with H2=1), all letters linear in Q2 are of order T^2.   PS=2: s/l >= T^2, with BM=1: B >= T^2, B = pi^2 beta^2 q, or BM=2: B <= T^2, for every j and with H2=1.
//             QH=1, 2 (only with PS=2 BM=1 H2=1): q <= h (the letter q_ is q/h) and q >= h (the letter h is h/q).
//             BIG=1 (with H2=1): the same chart for large Sigma: the end l, P l -> infinity, a22/l -> 0, U, c -> 1 away from the solutions with Q = 0.
//             LB=1: rho^2 = j^2+1/(P l)+U^2+c^2+p21^2+|1+a22/l|+|1-s/l|+kap^2(a11^2+a2^2)+(P/s)(j h22)^2 <= t1^2; s/l on both sides of 1; KMAX = upper bound for |k|.
// use: nil SIGN SCHART ZCHART t0 t1 seconds mask [seed]      nil P file: residuals      nil K file mask width: keep test      nil A: rounding test
// arithmetic: the processor rounds UP during the whole run (fesetround), an interval is stored as (-lower, upper).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <vector>
#include <map>
#include <array>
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
enum{c_,j_,M_,p_,o_,o2_,nu_,Zc_,x_,y_,al,be,ga,U_,Cc,Dd,p12,p21,g_,T_v,Eh,e_,se_,kR_,sk_,rr_,v2_,R_,su_,mu_,q11,qb,q22,S1,S2,X11,X12,X22,g11,g12,g22,C1,C2,ep_,th_,W_,h_,tau_,N_,w1_,w2_,X2_,ec_,ps_,oa_,ob_,og_,om_,rh_,tf_,t1_,t2_,t3_,t4_,t5_,t6_,t7_,t8_,t9_,C3_,HE_,um_,up_,Dt_,Ul_,ve_,ss_,ot_,Bj_,cs_,sn_,hq_,hd_,hs_,HH_,Yj_,k0_,kz_,xs_,u1_,u2_,u3_,u4_,u5_,u6_,Ka_,Kb_,oA_,oB_,P1_,RH_,G1_,rb_,Rk_,t_,ca_,da_,ua_,H_,pi_,kp_,w0_,XY_,Y2_,AL_,A1_,aj_,aJ_,gJ_,X1j_,X1J_,X2j_,X2J_,z0_,z1_,z2_,z3_,zW_,uw_,pJ_,pP_,jA_,jB_,j1_,jG_,bt_,qq_,VN};
static const char*NM[]={"|k|","j","M","s/l","o","o2","nu","Zc","x","y","alpha","beta","gamma","U","c","d","p12","p21","g^","T^","E^","e","se","kR","skR","rr","v2","R","su","mu","q11","qb","q22","S1","S2","X11","X12","X22","g11","g12","g22","C1","C2","etap^","theta^","W^","eta^","tau^","N^","a1/s","a2/s","X2","e_l","psi","w.a11","w.a22","w.a2","w","rho","F4","t1","t2","t3","t4","t5","t6","t7","t8","t9","C3","eta-eta'","um","up","Dt","U.","2-e","se-sk","w.tau","j.b","cos","sin","hq","hd","hs","HH","jY","j.k0","kz","j.x/s","u1","u2","u3","u4","u5","u6","kap2.al2","kap2.b2","w.al","w.b","P1","RH","G1","rb","R/k","t","|c~|","|d~|","|u~|","h","sqrt(s/l)","kp","y/s","lxy/s","xy/(ls)","j.al","j.a1","j.alpha","jj.alpha","jj.gamma","j.X11","jj.X11","j.X12","jj.X12","zL","z11","z22","z12","zW","U.w","p12.","p21.","w.j.al","w.j.b","w.j.a1","w.j.a2","beta_","q_"};
// ---- graded formulas: a sum over monomials in the six scale letters of (number + formula)
typedef array<int,6> Mo; static const int SL[6]={t_,H_,pi_,kp_,bt_,qq_}; static int HM=0,PM_=0,BM=0,LB=0,SC=1; static double KMAX=1; static int QH=0,BIG=0; static double H0v=.3; static Mo OR[VN],TT,K1; static vector<int> CV;      // CV: the letters whose product is equal to the product TT (= T)
struct GF{ map<Mo,F> e; map<Mo,double> c; }; static Mo operator+(Mo a,Mo b){for(int i=0;i<6;i++)a[i]+=b[i];return a;}
static GF gc(double v){GF g;if(v!=0)g.c[Mo{}]=v;return g;}
static void acc(GF&r,Mo n,F f,double s){ if(s!=1)f=s*f; auto it=r.e.find(n); if(it==r.e.end())r.e[n]=f; else it->second=it->second+f; } static void acn(GF&r,Mo n,double v){ r.c[n]+=v; if(r.c[n]==0)r.c.erase(n); }
static GF operator+(GF a,GF b){ for(auto&p:b.e)acc(a,p.first,p.second,1); for(auto&p:b.c)acn(a,p.first,p.second); return a; }
static GF operator-(GF a,GF b){ for(auto&p:b.e){auto it=a.e.find(p.first); if(it==a.e.end())a.e[p.first]=-1.*p.second; else it->second=it->second-p.second;} for(auto&p:b.c)acn(a,p.first,-p.second); return a; }
static GF operator*(GF a,GF b){ GF r; for(auto&p:a.e)for(auto&q:b.e)acc(r,p.first+q.first,p.second*q.second,1); for(auto&p:a.c)for(auto&q:b.e)acc(r,p.first+q.first,q.second,p.second); for(auto&p:a.e)for(auto&q:b.c)acc(r,p.first+q.first,p.second,q.second); for(auto&p:a.c)for(auto&q:b.c)acn(r,p.first+q.first,p.second*q.second); return r; }
static GF operator*(double c,GF a){return gc(c)*a;} static GF q2(GF a){ GF r; for(auto p=a.e.begin();p!=a.e.end();++p){acc(r,p->first+p->first,q2(p->second),1); for(auto q=next(p);q!=a.e.end();++q)acc(r,p->first+q->first,p->second*q->second,2); for(auto&q:a.c)acc(r,p->first+q.first,p->second,2*q.second);} for(auto p=a.c.begin();p!=a.c.end();++p){acn(r,p->first+p->first,p->second*p->second); for(auto q=next(p);q!=a.c.end();++q)acn(r,p->first+q->first,2*p->second*q->second);} return r; }
static GF mono(Mo m){GF g;g.e[m]=cn(1);return g;} static GF gx(int i){GF g;g.e[OR[i]]=V(i);return g;}
static F pw(int v,int n){ F f=V(v); if(n==1)return f; if(n%2==0){return n==2?q2(f):q2(pw(v,n/2));} return f*pw(v,n-1); }
static int nT(const Mo&m){int n=99;for(int i=0;i<6;i++)if(TT[i])n=min(n,m[i]);return max(0,n);}
static void rel(int bit,const char*nm,GF a,GF b,bool ge=false){ GF d=a-b; vector<pair<Mo,F>> w; { map<Mo,F> u; for(auto&p:d.e)u[p.first]=p.second; for(auto&p:d.c){auto it=u.find(p.first); if(it==u.end())u[p.first]=cn(p.second); else it->second=it->second+cn(p.second);} for(auto&p:u)w.push_back(p); } if(w.empty())return;
  while(true){ for(int i=0;i<6;i++){int m=99;for(auto&p:w)m=min(m,p.first[i]);for(auto&p:w)p.first[i]-=m;} bool ch=false;                                          // divide; all scale letters are > 0 at a solution
    for(int X:CV){ bool all=true,any=false; for(auto&p:w){if(p.first[X]>0)any=true;else if(nT(p.first)==0)all=false;} if(all&&any){ for(auto&p:w)if(p.first[X]==0){for(int i=0;i<6;i++)p.first[i]-=TT[i];for(int Y:CV)p.first[Y]++;} ch=true;break;} }
    if(!ch&&CV.size())for(int X=0;X<6;X++)if(TT[X]){ auto pr=[&](const Mo&m){for(int Y:CV)if(m[Y]<=0)return false;return true;}; bool all=true,any=false; for(auto&p:w){if(p.first[X]>0)any=true;else if(!pr(p.first))all=false;} if(all&&any){ for(auto&p:w)if(p.first[X]==0){for(int Y:CV)p.first[Y]--;for(int i=0;i<6;i++)p.first[i]+=TT[i];} ch=true;break;} }
    if(!ch)break; }      // T -> product or product -> T, where this allows one more division
  map<Mo,F> u; for(auto&p:w){auto it=u.find(p.first); if(it==u.end())u[p.first]=p.second; else it->second=it->second+p.second;}
  bool first=true; F r{0}; for(auto&p:u){ F f=p.second; for(int i=0;i<6;i++)if(p.first[i])f=pw(SL[i],p.first[i])*f; r=first?f:r+f; first=false; } int lo=G.size(); lay(r.i); if((int)G.size()-lo>8000){puts("relation too long");exit(1);} R.push_back({lo,(int)G.size(),bit,ge,nm}); }
static GF GV(int i){ GF g=gx(i),o=gc(1); if(LB){ switch(i){case be:return g-o;case AL_:return g-gc(.5);case A1_:case N_:case w1_:return g+gc(.5);case tau_:return g+o;case p_:return o-g;case su_:return (o-gx(p_))*(o-gx(U_));default:return g;} }
  if(i==Cc||i==Dd)return o-g; if(i==U_&&SC==2)return o-gx(o2_)*gx(su_); if(PM_==2&&i==U_){GF u;u.e[K1+K1]=V(su_);return o-u;} if(PM_==2&&i==p_)return mono({0,0,2}); return g; }
static void orders(int sc,int zc){ SC=sc; CV.clear(); const bool A=PM_==1,B=PM_==2; auto st=[&](initializer_list<int> L,Mo m){ if(!HM)m[1]=0; if(QH==2)m[5]+=m[1]; for(int i:L)OR[i]=m; }; for(int i=0;i<VN;i++)OR[i]=Mo{};
  if(LB){ st({c_,j_,U_,Cc,p21,aj_,X11,X12,ep_,S2,C2,rr_,rb_,kR_,sk_,HE_,um_,C3_,t1_,t3_,t5_,t7_,tf_,Ul_,pP_,pJ_},{1}); st({Zc_,p_,be,AL_,A1_,w1_,tau_,N_,aJ_,gJ_,w2_,q11,qb,g22,Eh,W_,h_,th_,up_,X22,X1j_,X2j_,S1,t6_,t9_,Y2_,hq_,hd_,hs_,HH_,Yj_,ca_,da_},{2}); st({X1J_,X2J_},{3}); st({Dt_},{4}); st({ob_,om_,rh_,t8_,Rk_,jA_,j1_},{-1}); st({jG_},{1}); return; }
  // QH (only s <= l, H2, B >= T^2): QH=1: q <= h, the letter q_ is q/h, so t = pi beta q_;  QH=2: q >= h, the letter h is h/q, so t h = pi beta
  if(B)CV={2}; if(BM==1){CV.push_back(4);if(QH!=2)CV.push_back(5);} else if(B)CV.push_back(3); TT=Mo{1,(HM&&QH!=1)?1:0}; const int hh=QH==1?1:0;
  const Mo t2{2,0},T2{2,2}, w=BM==2?T2:BM==1?(B?Mo{0,hh,2,0,2,1}:Mo{0,0,0,0,2,1}):B?Mo{1,1,1}:A?T2:Mo{1,1}, wp=!B?(A?Mo{}:w):BM==1?Mo{0,hh,0,0,2,1}:BM==2?Mo{0,0,0,2}:Mo{0,0,0,1}, k1=!B?Mo{}:BM==1?Mo{0,hh,0,0,1,1}:Mo{0,0,0,1};      // w: order of B;  wp: of B l/s;  k1: T/pi
  st({M_,g_,T_v,Dd,da_,e_,se_,v2_,mu_,q22,g11,g12,C1,th_,z0_,z1_,z2_,z3_,zW_,t4_,t7_,t8_,t9_,ss_,X2_,XY_,Ka_,Kb_},t2); st({be,AL_,A1_,aJ_,su_,ua_,Cc,ca_,Eh,q11,qb,S1,g22,W_,h_,tau_,N_,X22,X1J_,t6_,Y2_,P1_,RH_,k0_,kz_,u1_,u2_,u3_,u4_,u5_,u6_},T2);
  st({c_,kR_,sk_,S2,C2,C3_,ep_,t1_,t2_,t3_,t5_,HE_},{2,1}); st({x_,y_,al,ga,p12,R_,nu_},{1,0}); st({p21},{1,1}); st({j_,rb_},{0,1}); st({Zc_},{0,2}); st({Rk_,om_,uw_},{0,-1}); st({rr_},{sc==1?2:1,1}); if(A)st({p_},T2);
  st({aj_,X1j_},B?Mo{1,1,1}:A?T2:Mo{1,1}); st({X2J_,gJ_,Bj_,hq_,hd_,hs_,HH_,pJ_,pP_},w); st({w2_,Yj_},wp); st({w0_},k1); st({w1_},sc==2?T2:k1); st({X2j_},B?Mo{1,1,2}:A?Mo{3,3}:Mo{1,1});
  if(zc==2)st({X11,X12},B?Mo{1,1,1}:A?T2:Mo{1,1}); else {st({X11},{1,0});st({X12},B?Mo{1,0,1}:A?Mo{2,1}:Mo{1,0});}
  st({oa_,og_,jA_,j1_,jB_},B?Mo{1,0,1}:A?Mo{2,1}:Mo{1,0}); st({jG_},B?Mo{1,1,1}:A?Mo{2,2}:Mo{1,1}); st({ob_,oA_,oB_},B?Mo{1,-1,1}:A?Mo{2,0}:Mo{1,-1}); st({rh_},B?Mo{0,-1,1}:A?Mo{1,0}:Mo{0,-1}); st({tf_,ot_},B?Mo{2,1,1}:A?Mo{3,2}:Mo{2,1}); { Mo m=B?k1:A?Mo{}:Mo{1,1};m[1]+=1;st({xs_},m); } K1=k1; }
static void build(int sg,int sc,int zc){ orders(sc,zc); auto v=[&](int i){return GV(i);}; double s=sg; GF one=gc(1),nul=gc(0); GF c=v(c_),j=v(j_),M=v(M_),x=v(x_),y=v(y_),a=v(al),b=v(be),g=v(ga),U=v(U_),C=v(Cc),D=v(Dd),P12=v(p12),P21=v(p21),gh=v(g_),T=v(T_v),E=v(Eh),e=v(e_),W=v(W_),h=v(h_),t=v(tau_),n=v(N_),ep=v(ep_),th=v(th_),su=v(su_),mu=v(mu_),kR=v(kR_),sk=v(sk_),se=v(se_),v2=v(v2_),rr=v(rr_);
  GF AL=v(AL_),A1=v(A1_),aj=v(aj_),aJ=v(aJ_),gJ=v(gJ_),w0=v(w0_),w1=v(w1_),w2=v(w2_),um=v(um_),up=v(up_),x11=v(X11),x12=v(X12),x22=v(X22),x1j=v(X1j_),x1J=v(X1J_),x2j=v(X2j_),x2J=v(X2J_),ve=v(ve_),Y2=v(Y2_),XY=v(XY_);
  GF jj=q2(j),Z=v(Zc_),p=sc==1?v(p_):one,o2=sc==1?one:v(o2_),Q1=sc==1?M:v(nu_)*v(o2_),Q2=sc==1?M*p:v(nu_),K=.5*(M*(one+jj)),k2=q2(c),kk=one+k2,pU=p*U;
  auto zr=[&](int bit,const char*nm,GF lhs,GF rhs){ if(zc==1)rel(bit,nm,lhs,Z*rhs); else rel(bit,nm,Z*lhs,rhs); };       // lhs = Zc * rhs
  GF jx=.5*(aj+j*b), yj=PM_?p*w0:j*y, fh=C+jj*D, Vv=one-e-kR, vv=q2(C)+q2(P21)+jj*(q2(D)+q2(P12)), G4=4*gh+T, u1=one-U, cd=C-jj*D;
  // the letters linear in Q2:  AL = j al, A1 = j a1, aj = a11, aJ = j a11, gJ = j a2, b = a22/l.  From (c): 4 A1 (1+al/s) = O(T^2), so A1, AL, aJ and b are of order T^2 in every chart.
  rel(0,"aJ1",aJ,AL+A1); rel(0,"aJ2",b,AL-A1); rel(0,"aJ3",2*AL,aJ+b); rel(0,"aJ4",2*A1,aJ-b); rel(0,"aJ",aJ,j*aj); rel(0,"aj",aj,j*a); rel(0,"aj2",aj,2*yj+j*b); rel(0,"yJ",j*yj,.5*(aJ-jj*b)); rel(0,"gJ",gJ,jj*g); if(PM_)rel(0,"w0",p*w0,j*y);
  rel(0,"c=Mj",c,M*j); rel(0,"alpha",a,x+y); rel(0,"beta",b,x-y); if(sc==2){rel(0,"o2",v(o2_),q2(v(o_)));rel(0,"M=nu o",M,v(nu_)*v(o_));}
  rel(0,"mu",mu,sc==1?q2(M)*p:q2(v(nu_))); if(!LB&&PM_!=2)rel(0,"su",sc==1?su:o2*su,sc==1?p*u1:u1); rel(0,"ec",v(ec_)*(one+jj),one-jj);
  rel(0,"w1",p*w1,o2*A1); rel(0,"w2",p*w2,o2*gJ); if(PM_)rel(0,"N",n,2*(p*(q2(w0)+q2(w1)+2*q2(w2)))); else rel(0,"N",p*n,2*(o2*(q2(yj)+q2(A1)+2*q2(gJ))));
  rel(0,"tau",t,q2(b)+q2(aj)+jj*q2(g)+q2(gJ)); rel(0,"W",W,v(q11)+v(qb)+jj*(v(q22)+v(qb))); rel(0,"h",h,v(g22)+jj*(v(g11)+v(g12))+q2(jj)*v(g12));
  zr(0,"e",e,o2*E); zr(0,"se",se,p*E); zr(0,"v2",v2,q2(rr)); zr(0,"kR",s*kR,Q1*(jj*rr)); zr(0,"skR",s*sk,Q2*(jj*rr)); zr(0,"R",v(R_),(sc==1?j:v(o_)*j)*rr); rel(0,"rr",s*rr,Q1*fh-Q2*U);
  rel(1,"q11be",v(q11)*q2(b),v(q22)*q2(aJ)); rel(1,"qbbe",v(qb)*q2(b),v(q22)*q2(gJ)); rel(1,"q11ga",v(q11)*q2(g),v(qb)*q2(a)); rel(1,"q11gJ",v(q11)*q2(gJ),v(qb)*q2(aJ));
  rel(28,"ve",ve,gc(2)-e); rel(2,"V",E*(gc(2)-e),jj*(v2+6*gh+T)+h+W); rel(28,"V'",E*ve,jj*(v2+6*gh+T)+h+W); rel(3,"I",su*(one+U)+mu*jj,jj*(2*gh+T)+W+h+2*n); rel(4,"X",jj*T+t+h+2*n+4*AL+4*s*(M*(j*jx)),4*(jj*gh));
  rel(5,"A",mu+v2+4*s*(M*x)+2*(M*K),2*gh+2*s*M); GF mn=sc==1?M:v(nu_), rbb=v(rb_); rel(0,"rb",rbb,sc==1?fh-pU:o2*fh-U); rel(0,"rr2",s*rr,mn*rbb); zr(5,"psi",v(ps_),mn*q2(rbb)); rel(5,"psiM",M*v(ps_),sc==1?v2:v(o_)*v2);
  GF Rk=v(Rk_); zr(0,"Rk",Rk,rbb); rel(0,"R=kRk",s*v(R_),c*Rk); rel(0,"kR=k*R",s*kR,c*v(R_)); rel(0,"sk2",sk,mu*(jj*Rk)); rel(0,"ERk",E*Rk,e*fh-U*se); rel(0,"se2",o2*se,p*e); rel(0,"sk3",o2*sk,p*kR); if(LB)rel(0,"kmax",gc(KMAX),c,true);
  if(zc==1)rel(12,"CS",p*(Z*(h*(t*q2(U)))),q2(ep),true); else rel(12,"CS",p*(h*(t*q2(U))),Z*q2(ep),true); rel(21,"CS2",p*(e*(ve*(t*q2(U)))),o2*q2(ep),true);
  rel(15,"SbR",su*u1+mu*jj+E+2*(jj*gh),2*(U*sk)+E*Rk+jj*v2+2*(h-ep+n)); rel(13,"U+Phi",fh*(e+kR)+U*(se-sk)+h+W,2*th+E+jj*G4); rel(13,"U+Phi'",e*(up+2*(o2*(jj*D)))+kR*(o2*fh-pU)+o2*(h+W),o2*(2*th+E+jj*G4));      // up = p U+o2 (c-j^2 d)
  rel(5,"G1",M*v(G1_),gh); if(sc==1)rel(5,"A/k",M*p+v(ps_)+4*s*x,2*v(G1_)+2*(gc(s)-K)); else rel(5,"A/k",v(nu_)+v(ps_)+4*s*(v(o_)*x),v(o_)*(2*v(G1_)+2*(gc(s)-K)));
  rel(6,"r",C+D,2*Vv); rel(6,"E",U*su+fh-vv,E+jj*G4+W); if(sc==1)rel(6,"Eup",up+2*(jj*D)-pU*U-vv,E+jj*G4+W); rel(7,"D",(one+jj)*kk,4*s*(M*jj)+2*(jj*G4)+vv+t+h+W);
  GF D3=su*u1+q2(one-C)+q2(P21)+jj*(q2(one-D)+q2(P12)); rel(8,"C",2*s*(M*jj)-4*AL,jj*(2*gh+T)+W+D3+E*e); rel(8,"S2",4*(jj*gh)+W+D3+E*e+mu*jj+2*(M*(jj*K))+jj*v2,4*s*(M*jj)+h+2*n+t);
  GF lY=4*s*(M*y), X4=4*v(X2_), xw=x*w1;       // l Y = 4 k l y+4 XY, XY = (l/s) x y, Y2 = XY/l^2
  rel(0,"XY",p*XY,o2*(x*y)); rel(0,"Y2",Y2,jj*XY); if(PM_)rel(0,"Y2w",Y2,jx*w0); else rel(0,"Y2w",p*Y2,o2*(jx*yj)); if(PM_)rel(25,"XYal",(one+jj)*Y2,2*(j*(AL*w0))+(one-jj)*(p*q2(w0))); else rel(25,"XYal",(one+jj)*(p*Y2),o2*(2*(j*(AL*yj))+(one-jj)*q2(yj)));
  rel(0,"XYsq",v(ec_)*(q2(one+jj)*XY)+(sc==1?p*q2(w1):o2*q2(A1)),nul,true); if(PM_)rel(0,"XYp",(one+jj)*(v(ec_)*Y2),p*(w0*((one+jj)*w0-2*(j*w1))));
  GF ra=kk-(2*s*M+G4+lY+q2(a)+q2(g)+v(q22)+v(qb)+v(g11)+v(g12)+q2(D)+q2(P12)); rel(9,"(a')",ra,4*XY); if(!PM_){rel(0,"X2",p*v(X2_),o2*(v(ec_)*q2(x)));rel(9,"(a)",(one+jj)*(ra-X4),8*xw);}
  GF rb=kk-(jj*(2*s*M+G4-lY)+q2(b)+q2(gJ)+v(q11)+v(qb)+v(g22)+q2(jj)*v(g12)+q2(C)+q2(P21)); rel(10,"(b')",rb+4*Y2,nul);
  rel(11,"(c)",kk,jj*(2*s*M+G4)+4*(A1+AL*w1)+q2(aj)+q2(gJ)+v(qb)+jj*v(q22)+jj*(v(g11)+jj*v(g12))+q2(C)+jj*q2(P12));
  rel(11,"(d)",jj*kk+4*(A1+AL*w1),jj*(2*s*M+G4)+jj*q2(g)+q2(b)+v(q11)+jj*v(qb)+v(g22)+jj*v(g12)+q2(P21)+jj*q2(D));
  { GF cA=4*(A1*(p+o2*AL)), n2p=4*(o2*(q2(yj)+q2(A1)+2*q2(gJ)));       // the same with p w1 = A1 and p N = .. put in: no letter that may be infinite stands beside a constant
  rel(11,"(c)p",p*(kk-(jj*(2*s*M+G4)+q2(aj)+q2(gJ)+v(qb)+jj*v(q22)+jj*(v(g11)+jj*v(g12))+q2(C)+jj*q2(P12))),cA); rel(11,"(d)p",p*(jj*(2*s*M+G4)+jj*q2(g)+q2(b)+v(q11)+jj*v(qb)+v(g22)+jj*v(g12)+q2(P21)+jj*q2(D)-jj*kk),cA);
  if(!PM_){ rel(3,"Ip",p*(su*(one+U)+mu*jj-jj*(2*gh+T)-W-h),n2p); rel(4,"Xp",p*(4*(jj*gh)-jj*T-t-h-4*AL-4*s*(M*(j*jx))),n2p); } }
  rel(12,"U",U*(se-sk-su)+ep,th-W); rel(13,"Phi",vv-fh*Vv+h-ep,th-W); rel(14,"th",q2(th)*t,q2(jj*T)*W); rel(15,"Sb",su*u1+mu*jj+E+2*(jj*gh)+U*se,2*(U*sk)+e*fh+jj*v2+2*(h-ep+n));
  rel(28,"um",um,pU-o2*cd); rel(28,"up",up,pU+o2*cd); GF jP=j*P12;
  rel(16,"X11",x11,um*a-2*(o2*(P12*gJ))); rel(16,"X1j",x1j,um*aj-2*(o2*(jP*gJ))); rel(16,"X1J",x1J,um*aJ-2*(o2*(jj*(P12*gJ)))); rel(16,"X22",x22,up*b-2*(o2*(P21*gJ))); rel(16,"X12",x12,pU*g-o2*(P12*b+P21*a)); rel(16,"X2j",x2j,pU*(j*g)-o2*(jP*b+P21*aj)); rel(16,"jX11",x1j,j*x11); rel(16,"jjX11",x1J,j*x1j); rel(16,"jX12",x2j,j*x12); rel(16,"jjX12",x2J,j*x2j); rel(16,"X2J",x2J,pU*gJ-o2*(jj*(P12*b)+P21*aJ));
  zr(16,"g11",p*v(g11),q2(x11)); zr(16,"g11j",p*(jj*v(g11)),q2(x1j)); zr(16,"g12",p*v(g12),q2(x12)); zr(16,"g12j",p*(jj*v(g12)),q2(x2j)); zr(16,"g22",p*v(g22),q2(x22)); zr(16,"C1",p*v(C1),x11*x12); zr(16,"C1j",p*(j*v(C1)),x1j*x12); zr(16,"C2",p*v(C2),x22*x12); zr(16,"C3",p*v(C3_),x11*x22); zr(16,"C3j",p*(j*v(C3_)),x1j*x22);
  zr(16,"etap",ep,U*(b*x22+aj*x1j+gJ*(x12+j*x2j))); rel(16,"etapt",o2*ep,pU*(v(t1_)+v(t2_)+(one+jj)*v(t7_)));
  rel(17,"S1",q2(v(S1)),v(q11)*v(qb)); rel(17,"S2",q2(v(S2)),v(q22)*v(qb)); rel(17,"S1a",v(S1)*g,v(qb)*a); rel(17,"S1J",v(S1)*gJ,v(qb)*aJ); rel(17,"S2a",v(S2)*gJ,v(qb)*b);
  GF eq=4*gJ+4*(AL*w2)+2*(gJ*x)+jj*(v(C1)+v(C2)), mq=4*s*(M*gJ)+4*(x*w2)+2*(AL*g)+jj*v(C1)+v(C2);
  rel(18,"(e)",C*P21+jj*(D*P12)+eq,v(S1)+jj*v(S2)); rel(19,"(m)",mq,v(S1)+v(S2)+C*P12+D*P21); rel(24,"e-m",P21*(C-D)-P12*cd+eq+mq,2*v(S1)+(one+jj)*v(S2)); rel(24,"C1C1",q2(v(C1)),v(g11)*v(g12)); rel(24,"C2C2",q2(v(C2)),v(g22)*v(g12));
  GF oa=v(oa_),ob=v(ob_),og=v(og_),om=v(om_),rh=v(rh_),tf=v(tf_),uw=v(uw_),jA=v(jA_),jo=v(j1_),jG=v(jG_); zr(22,"oa2",q2(oa),p*v(q11)); zr(22,"ob2",q2(ob),p*v(q22)); zr(22,"og2",q2(og),p*v(qb)); rel(22,"oag",oa*g,og*a); rel(22,"obg",ob*gJ,og*b); rel(22,"om11",oa,om*aj); rel(22,"om22",j*ob,om*b); rel(22,"om12",og,om*(j*g)); rel(22,"om12j",j*og,om*gJ); zr(22,"rho2",q2(rh),p); rel(22,"uw",uw,U*om); rel(22,"jA",jA,om*AL); rel(22,"j1",jo,om*A1); rel(22,"jG",jG,om*gJ); rel(22,"jaJ",j*oa,jA+jo); rel(22,"jb",j*ob,jA-jo);
  zr(22,"t1",p*v(t1_),o2*(aj*x1j)); zr(22,"t2",p*v(t2_),o2*(b*x22)); zr(22,"t3",p*v(t3_),o2*(gJ*x11)); zr(22,"t3j",p*(j*v(t3_)),o2*(gJ*x1j)); zr(22,"t4",p*v(t4_),o2*(b*x12)); zr(22,"t4j",p*(j*v(t4_)),o2*(b*x2j)); zr(22,"t5",p*v(t5_),o2*(aj*x2j)); zr(22,"t6",p*v(t6_),o2*(gJ*x22));
  zr(22,"t7",p*v(t7_),o2*(gJ*x12)); zr(22,"t8",p*v(t8_),o2*(b*x11)); zr(22,"t8j",p*(j*v(t8_)),o2*(b*x1j)); zr(22,"t9",p*v(t9_),o2*(aJ*x22));
  rel(22,"Bd",.5*(C-D),v(t1_)-v(t2_)+U*og); rel(22,"B12",P12,2*v(t3_)+(one+jj)*v(t4_)+U*ob); rel(22,"B21",P21+U*oa,(one+jj)*v(t5_)+2*v(t6_)); rel(22,"Bdj",j*(.5*(C-D)-v(t1_)+v(t2_)),uw*gJ);
  { GF pj=v(pJ_),pp=v(pP_); rel(22,"pJ",pj,P12); rel(22,"pP",pp,P21); GF q3=2*v(t3_)+(one+jj)*v(t4_), q5=(one+jj)*v(t5_)+2*v(t6_); rel(22,"B12p",pj,q3+U*ob); rel(22,"B12j",j*pj,j*q3+uw*b); rel(22,"B21p",pp+uw*aj,q5); rel(22,"B21j",j*pp+uw*aJ,j*q5);      // p12, p21 once more, now of the order of B: near B >> T^2 all of (e), (m), (B12), (B21) are of this order
      rel(22,"B21Bd",(q5-pp)*gJ,(.5*(C-D)-v(t1_)+v(t2_))*aJ); rel(18,"(e)p",C*pp+jj*(D*pj)+eq,v(S1)+jj*v(S2)); rel(19,"(m)p",mq,v(S1)+v(S2)+C*pj+D*pp); rel(24,"(e-m)p",pp*(C-D)-pj*cd+eq+mq,2*v(S1)+(one+jj)*v(S2)); }
  // bit 29: Pl = P l; Pl x (each term of (V)) is at most e(2-e), so the products t1..t9 have bounds that do not contain P
  GF zL=v(z0_),z1=v(z1_),z2=v(z2_),z3=v(z3_),zW=v(zW_); zr(29,"z0",zL,o2*(jj*(6*gh+T))); zr(29,"z1",z1,o2*(jj*v(g11))); zr(29,"z2",z2,o2*v(g22)); zr(29,"z3",z3,o2*(jj*v(g12))); zr(29,"zW",zW,o2*W); rel(29,"eV",e*ve,q2(v(R_))+zL+z1+z2+(one+jj)*z3+zW);
  rel(29,"T1",p*q2(v(t1_)),o2*(q2(aj)*z1)); rel(29,"T2",p*q2(v(t2_)),o2*(q2(b)*z2)); rel(29,"T3",p*q2(v(t3_)),o2*(q2(j*g)*z1)); rel(29,"T3j",p*q2(j*v(t3_)),o2*(q2(gJ)*z1)); rel(29,"T4",p*q2(j*v(t4_)),o2*(q2(b)*z3)); rel(29,"T5",p*q2(v(t5_)),o2*(q2(aj)*z3)); rel(29,"T6",p*q2(v(t6_)),o2*(q2(gJ)*z2));
  rel(29,"T7",p*q2(j*v(t7_)),o2*(q2(gJ)*z3)); rel(29,"T8",p*q2(j*v(t8_)),o2*(q2(b)*z1)); rel(29,"T9",p*q2(v(t9_)),o2*(q2(aJ)*z2)); rel(29,"oW",o2*(q2(oa)+q2(og)+jj*(q2(ob)+q2(og))),p*zW);
  GF fr=x2j*cd+j*(x22*P12)-x1j*P21; zr(23,"F4",tf-om*t,fr); zr(23,"F4s",tf-((jA-jo)*b+oa*aj+og*(j*g)+jG*gJ),fr); zr(23,"F4u",jj*tf-(jj*((jA-jo)*b)+(jA+jo)*aJ+(one+jj)*(jG*gJ)),j*(x2J*cd+jj*(x22*P12)-x1J*P21)); rel(23,"F4T",q2(tf),q2(rh*(jj*T))); zr(23,"F4th",om*tf,p*th);
  GF Bj=v(Bj_),cs=v(cs_),sn=v(sn_),S0=.5*(one-jj),S1=.5*(one+jj),hq=v(hq_),hd=v(hd_),hs=v(hs_),HH=v(HH_),Yj=v(Yj_),k0=v(k0_),xs=v(xs_),m2=q2(S0*sn),RH=v(RH_),P1=v(P1_);
  // bit 26: the sum rule l(C)-2l(E)-l(V)+(a), and its combination with (b) and (c): exact, all terms but (j gamma)^2 have a fixed sign (x s/l for s <= l, x (l/s)^2 for s >= l)
  rel(26,"SR",jj*(G4+4*gh)+W+v(q11)+v(qb)+v(g22)+q2(jj)*v(g12)+jj*v2+k2*jj+q2(P21)+q2(C)-one-4*AL-q2(aj)-jj*q2(g)-jj*lY-4*Y2,su*(one+U));
  { GF su3=jj*(G4+4*gh)+W+jj*v2+k2*jj+q2(C)+v(qb)+jj*v(q22)+jj*(v(g11)+jj*v(g12))+jj*q2(P12); if(sc==1)rel(26,"SUM",p*(su3+pU*U)+q2(aJ),p*(jj*q2(g))+q2(b+p)+p*q2(one+b)); else rel(26,"SUM",o2*su3+q2(U)+q2(o2*aJ),o2*(jj*q2(g))+q2(o2*b+one)+o2*q2(one+b)); }
  if(!LB){ rel(25,"p1",Bj*cs,A1); rel(25,"p2",Bj*sn,gJ); rel(25,"p3",q2(cs)+q2(sn),one); rel(25,"p4",q2(Bj),q2(A1)+q2(gJ));
  rel(25,"kz",p*v(kz_),sc==1?q2(2*jx-s*(j*(M*p))):q2(2*(v(o_)*jx)-s*(j*v(nu_)))); rel(25,"k0",k0,2*(k2*S1)+t+12*s*(M*(j*jx))+v(kz_)); rel(25,"Z>=",jj*(th-W),m2*(jj*(2*gh+T)+k0),true); rel(25,"ot",q2(v(ot_)),q2(rh)*(W*t)); zr(25,"F4b",tf-v(ot_),fr);
  rel(27,"hq",hq,cs*x2J-.5*(sn*(x1J-x22))); rel(27,"hd",hd,.5*(cs*(x1J-x22))+sn*x2J); rel(27,"hs",hs,x1J+x22); rel(27,"HH",HH,2*(S1*hq)-S0*(sn*hs));
  zr(27,"Yj",p*Yj,o2*HH); zr(27,"u1",p*v(u1_),q2(hq)); zr(27,"u2",p*v(u2_),hq*hs); zr(27,"u3",p*v(u3_),hq*hd); zr(27,"u4",p*v(u4_),hs*hd); zr(27,"u5",p*v(u5_),q2(hs)); zr(27,"u6",p*v(u6_),q2(hd)); rel(27,"us",2*v(u1_)+2*v(u6_)+.5*v(u5_),v(g22)+q2(jj)*(v(g11)+2*v(g12))); rel(27,"u15",q2(v(u2_)),v(u1_)*v(u5_)); rel(27,"u16",q2(v(u3_)),v(u1_)*v(u6_)); rel(27,"u56",q2(v(u4_)),v(u5_)*v(u6_)); rel(27,"xs",p*xs,o2*(j*jx));
  GF Ka=v(Ka_),Kb=v(Kb_),oA=v(oA_),oB=v(oB_),jB=v(jB_); rel(27,"Ks",Ka+Kb,.5*(v(q11)+v(q22))+v(qb)); rel(27,"Kr",Ka*q2(Bj),Kb*q2(AL)); rel(27,"oA",2*oA,oa+ob); rel(27,"oB1",2*(oB*cs),oa-ob); rel(27,"oB2",oB*sn,og);
  rel(27,"jB",jB,om*Bj); rel(27,"jA2",jA,j*oA); rel(27,"jB2",jB,j*oB); rel(27,"j12",jo,jB*cs); rel(27,"jG2",jG,jB*sn);
  rel(27,"P1",P1,jj*(th-W-q2(U)*(q2(oa)+q2(og)+jj*(q2(ob)+q2(og))))); rel(27,"P1j",P1,jj*(th-W)-q2(U)*(q2(jA+jo)+q2(jG)+jj*(q2(jA-jo)+q2(jG)))); rel(27,"RH",RH,m2*(h+jj*v2)+2*(S1*v(u1_))-2*(S0*(sn*v(u2_))));
  GF pb=m2*(jj*(2*gh+T)+k0)+RH+q2(Yj)*t; rel(27,"P1b",P1,pb-2*(U*(Yj*(2*(S0*(cs*(oA*AL+oB*Bj)))+4*(S1*(oA*Bj)))))); rel(27,"P1bj",j*P1,j*pb-2*(U*(Yj*(2*(S0*(cs*(jA*AL+jB*Bj)))+4*(S1*(jA*Bj))))));
  GF E3=2*(S0*(AL*A1))+2*(S1*q2(Bj)), dJ=P21*aJ-jj*(P12*b)-gJ*cd, br=Yj*(2*(S0*(cs*AL))+2*(S1*Bj))+jj*(S0*(sn*(cs*(C-D)+sn*(P12+P21))));
  GF e8=8*(jj*(q2(Bj)+AL*(A1*w1+gJ*w2)))-2*(AL*P1)+4*(S0*(A1*(q2(AL)+q2(Bj))))+8*(S1*(AL*q2(Bj)))+4*((s*(jj*M)+xs)*E3)+2*(Bj*(2*(S1*v(u4_))+2*(S0*(cs*(.25*v(u5_)+v(u6_))))-2*(S0*(sn*v(u3_)))))
     -2*(jj*(2*(S0*(A1*(Ka+Kb)))+4*(S1*(Kb*AL))))-2*(q2(U)*(2*(S0*(A1*(q2(jA)+q2(jB))))+4*(S1*(q2(jB)*AL))))-2*(Bj*(Yj*dJ));
  rel(27,"(8)",e8,2*(U*((oA*AL-oB*Bj)*br))); rel(27,"(8j)",j*e8,2*(U*((jA*AL-jB*Bj)*br))); }
  // bit 28: eta-eta' = (P/s) tr(m B H) as a sum of products, (U)-(Phi)
  GF t7=v(t7_),t8=v(t8_),t9=v(t9_),C3=v(C3_),HE=v(HE_); rel(28,"HE",HE,h-ep); rel(28,"HEt",HE+cd*(v(t1_)-v(t2_))+2*(jj*(P12*v(t3_)))+(one+jj)*(jj*(P12*v(t4_))+P21*v(t5_))+2*(P21*v(t6_)),nul);
  rel(28,"C3C3",q2(C3),v(g11)*v(g22)); rel(28,"dt1",um*v(t1_),o2*(jj*(v(g11)+2*(P12*v(t3_))))); rel(28,"dt2",up*v(t2_),o2*(v(g22)+2*(P21*v(t6_))));
  rel(28,"dt3",pU*v(t3_),o2*(jj*(v(C1)+P12*t8)+P21*v(t1_))); rel(28,"dt4",up*v(t4_),o2*(v(C2)+2*(P21*t7))); rel(28,"dt5",um*v(t5_),o2*(jj*(v(C1)+2*(P12*t7))));
  rel(28,"dt6",pU*v(t6_),o2*(jj*(v(C2)+P12*v(t2_))+P21*t9)); rel(28,"dt7",pU*t7,o2*(jj*(v(g12)+P12*v(t4_))+P21*v(t5_))); rel(28,"dt8",up*t8,o2*(C3+2*(P21*v(t3_)))); rel(28,"dt9",um*t9,o2*(jj*(C3+2*(P12*v(t6_)))));
  GF uu=um*up, Dt=v(Dt_), oj=o2*jj; rel(28,"Dt",Dt,pU*(uu-4*(jj*(q2(o2)*(P12*P21)))));
  rel(28,"st3",Dt*v(t3_),oj*(uu*v(C1)+o2*(um*(P12*C3)+up*(P21*v(g11))))); rel(28,"st6",Dt*v(t6_),oj*(uu*v(C2)+o2*(um*(P12*v(g22))+up*(P21*C3)))); rel(28,"st7",Dt*t7,oj*(uu*v(g12)+o2*(um*(P12*v(C2))+up*(P21*v(C1)))));
  { GF u1c=gx(Cc),u1d=gx(Dd); if(LB){u1c=one-C;u1d=one-D;} rel(28,"KR",kR*fh+E*Rk+U*sk+U*su+q2(P21)+jj*q2(P12)+2*HE,C*u1c+jj*(D*u1d)+h);      // (U)-(Phi) with (r) and (ERk) put in: (f-sU)[P k^2 (f+sU)+e] = l c(1-c)+j d(1-d)-sU(1-U)-l p21^2-j p12^2+eta-2(eta-eta'); the three terms on the left have one sign
  }
  rel(28,"Ul",v(Ul_),U); rel(28,"ss",v(ss_),se-sk); rel(28,"U-Phi",v(Ul_)*(v(ss_)-su),.5*((C-D)*cd)+q2(P21)+jj*q2(P12)-h+2*HE);
  if(sg>0){ rel(20,"ThD1",gc(.4000001)+c,K,true); rel(20,"ThD2",gc(2)+c,3*K,true); } else rel(20,"ThE",gc(.4000001),K,true); rel(21,"R2",e*ve,q2(v(R_)),true);
  // normalisation: the scale letters are what they are called
  Mo tm{};tm[0]=1; Mo hm{};hm[1]=1;if(QH==2)hm[5]=1; auto sqa=[&](int i,int k){GF u=gx(i),w=gx(k);rel(0,"abs",q2(u),q2(w));};
  if(LB){ sqa(ca_,be); sqa(da_,p_); rel(0,"norm",jj+Z+q2(U)+q2(C)+q2(P21)+gx(ca_)+gx(da_)+v(q11)+v(qb)+v(g22),mono(Mo{2})); return; }
  sqa(ca_,Cc); sqa(da_,Dd); sqa(ua_,su_); GF R2=q2(b)+v(q11)+v(qb)+v(g22)+q2(P21)+gx(ca_)+gx(ua_), sm=2*M+4*gh+T+q2(a)+q2(g)+v(q22)+v(g11)+v(g12)+q2(P12)+gx(da_)+R2; if(PM_==1&&!HM)sm=sm+p; rel(0,"norm",sm,q2(mono(tm)));
  if(HM)rel(0,"norm2",q2(mono(tm))*(jj+Z)+R2+(PM_==1?p:nul),q2(mono(tm)*mono(hm)));
  if(QH==2)rel(0,"h<=h0",gc(H0v),mono(hm),true);
  if(CV.size()){ F f=V(t_); if(TT[1])f=f*V(H_); F q=V(SL[CV[0]]); for(size_t i=1;i<CV.size();i++)q=q*V(SL[CV[i]]); rel(0,"T",f,q); } }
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
struct Bx{Iv v[VN];int d;}; static double CUT=0; static double Wt[VN]; static double TOL=1e-7;
static bool contract(Bx&b){ for(int q=0;q<8;q++){ double w0[VN],g=0; for(int i=0;i<VN;i++)w0[i]=b.v[i].n+b.v[i].h; for(const Rel&r:R)if(MASK>>r.bit&1)if(!revise(r,b.v))return false; for(int i=0;i<VN;i++)if(Wt[i]>0){double a=w0[i],n=b.v[i].n+b.v[i].h; g=max(g,(a-n)*Wt[i]/(a*Wt[i]+.02));} if(g<.12)break; } return true; }
static bool split(const Bx&b,Bx&x,Bx&y){ int k=-1;double g=TOL; for(int i=0;i<VN;i++){double w=(b.v[i].n+b.v[i].h)*Wt[i]; if(w>g){g=w;k=i;}} if(k<0)return false; double lo=-b.v[k].n,hi=b.v[k].h,m=lo+(hi-lo)*.5; x=y=b; x.v[k].h=m; y.v[k].n=-m; x.d=y.d=b.d+1; return true; }
// start box, by hand (NOTES5.md, Section 3).  The letters without a line here have no bound at all.
static void start(Bx&r,int sg,double k0,double k1){ r.d=0; for(int i=0;i<VN;i++){r.v[i]={INF,INF};Wt[i]=0;} auto set=[&](int i,double l,double h,double w){r.v[i]={-l,h};Wt[i]=w;};   // k0,k1 = range of t (of rho with LB=1)
  set(t_,k0,k1,(PM_==2||BM==1)?0:1/k1); set(j_,0,1,1.5); set(Zc_,0,1,1.2); set(ec_,0,1,0); set(cs_,-1,1,0); set(sn_,0,1,0);
  for(int i:{v2_,ps_,G1_,mu_,Eh,W_,h_,tau_,N_,X2_,Bj_,k0_,kz_,u1_,u5_,u6_,Ka_,Kb_,RH_,th_,z0_,z1_,z2_,z3_,zW_,gJ_,ga})set(i,0,INF,0);
  if(LB){ double Mm=sg>0?2*min(.4000001+KMAX,(2+KMAX)/3*1.0000001):.8000002; set(M_,0,Mm,1); set(x_,-5.5,5.5,1); set(y_,-3.5,3.5,.5); set(al,-5,5,.7); set(ga,0,3.5,.6); set(Dd,-3.5,3.5,.8); set(p12,-3.5,3.5,.5); set(g_,0,3,.8); set(T_v,0,12,.3); set(e_,0,2,1); set(R_,-1,1,1); set(mu_,0,64,0); set(v2_,0,64,0); for(int i:{q22,g11,g12})set(i,0,12,.2);
    for(int i:{U_,Cc,p21,be,p_})set(i,-1,1,1); for(int i:{q11,qb,g22})set(i,0,1,.5); set(ca_,0,1,0); set(da_,0,1,0); set(tau_,-INF,INF,0); set(N_,-INF,INF,0); return; }
  set(c_,0,.5,0); set(M_,0,.5,2); set(x_,-1,1,.4); set(y_,-1,1,.4); set(al,-1,1,.7); set(ga,0,1,.7); set(Cc,-1,1,1); set(Dd,-1,1,1); set(su_,-1,1,1); for(int i:{p12,p21})set(i,-1,1,1); set(AL_,-1.5,1.5,.5); set(A1_,-3.5,3.5,.4);
  set(g_,0,.25,3); set(T_v,0,1,1); set(e_,0,3,.7); set(ve_,max(0.,2-3.0001*k1*k1),2,0); set(R_,-3,3,.5); for(int i:{q11,qb,q22,g11,g12,g22})set(i,0,1,.8); for(int i:{ca_,da_,ua_})set(i,0,1,0);
  if(!PM_){ set(o_,0,1,1.5); set(o2_,0,1,0); set(nu_,0,3,.7); }
  if(PM_==1){ set(p_,0,.5000001,1.5); set(U_,-1.42,1.42,1); set(w0_,-.75,.75,.5); set(w1_,-.75,.75,.5); set(w2_,0,.75,.7); }
  if(PM_==2){ set(pi_,0,1,1.5); set(Ul_,-1.42,1.42,0); set(w0_,-.75,.75,.5); set(w1_,-.75,.75,.5); if(BM!=1)set(kp_,0,1,1.5); }
  if(!PM_&&BM==0)set(gJ_,0,1,1); if(BM==2){set(Bj_,0,1,.5);set(gJ_,0,1,1);set(cs_,-1,1,.3);} if(BM==1){set(Bj_,1,1,0);set(bt_,0,PM_==2?.72:1,1.5);set(qq_,0,1,1.5);set(cs_,-1,1,.6);}
  if(HM){ if(QH==2)set(H_,0,1,1.5); else set(H_,0,H0v,1.5/H0v); }
  if(BIG)for(int i:{AL_,A1_,w0_,w1_,w2_})set(i,-INF,INF,0); /* BIG: the second blow-up with Sigma up to t1^2 of order 10; for these letters no bound is proved, none is used */ }
static double sq1(Iv a){return max(pp(a.n,a.n),pp(a.h,a.h));}
static bool incut(const Bx&b){ if(HM||LB)return false; const Iv*v=b.v; double S=sq1(v[j_])+v[Zc_].h+pp(sq1(v[t_]),sq1(v[be]))+v[q11].h+v[qb].h+v[g22].h+sq1(v[p21])+v[ca_].h+v[ua_].h; return S<=CUT*CUT*(1-1e-12); }   // the corner l, Zc -> infinity, covered by the second blow-up (H2=1, H0=CUT); Z-chart 2 only
static double val(int i,const double*D){ const Nd&q=G[i]; switch(q.op){case 'v':return D[q.a];case 'c':return q.c;case '+':return val(q.a,D)+val(q.b,D);case '-':return val(q.a,D)-val(q.b,D);case '*':return val(q.a,D)*val(q.b,D);default:{double t=val(q.a,D);return t*t;}} }
static double mag(int i,const double*D){ const Nd&q=G[i]; switch(q.op){case 'v':return fabs(D[q.a]);case 'c':return fabs(q.c);case '+':case '-':return mag(q.a,D)+mag(q.b,D);case '*':return mag(q.a,D)*mag(q.b,D);default:{double t=mag(q.a,D);return t*t;}} }
// from the 15 numbers of a point (units F0 = 1, not divided by P): physical letters first, then divided by their orders
static bool letters(const double*q,int sg,int sc,int zc,double*D){ for(int i=0;i<VN;i++)D[i]=0;
  double k=q[0],S=q[1],P0=q[3],l=S+sqrt(S*S-1),j=1/l,s=q[2]/P0,g=q[4]/P0,T=q[5]/P0,a_=q[6]/P0,x=q[7]/P0,a2=q[8]/P0,ka=q[9],U=q[10],C=q[11]+q[12],DD=q[11]-q[12],b12=q[13]+q[14],b21=q[13]-q[14]; if(a2<0){a2=-a2;b12=-b12;b21=-b21;ka=-ka;} double ka0=q[9];
  double sh=(l-j)/2,a1=(x-S*a_)/sh,y=S*a1+sh*a_,c=fabs(k),a11=a_+a1,a22=a_-a1,f=l*C+j*DD,r=k*(f-s*U),RA=P0*r,H=(C+DD)/2+k*RA,qq=ka*ka,om=l/s,o=sqrt(om),h11=(s*U-l*C+j*DD)*a11-2*b12*j*a2,h22=(s*U+l*C-j*DD)*a22-2*l*b21*a2,h12=s*U*a2-b12*j*a22-l*b21*a11,PS=P0/s,jj=j*j,e=1-H,E=e/P0,Zc=sc==1?P0*l:P0*s,xs=sc==1?1:om,Pl=P0*l;
  D[c_]=c;D[j_]=j;D[M_]=c*l;D[p_]=s/l;D[o_]=o;D[o2_]=om;D[nu_]=c*sqrt(s*l);D[Zc_]=zc==1?Zc:1/Zc;D[x_]=x;D[y_]=y;D[al]=l*a11;D[be]=a22*j;D[ga]=l*a2;D[U_]=D[Ul_]=U;D[Cc]=C;D[Dd]=DD;D[p12]=b12;D[p21]=b21;D[g_]=l*g;D[T_v]=l*T;D[Eh]=E*j;D[e_]=e;D[ve_]=2-e;D[se_]=s*j*e;D[kR_]=k*RA;D[sk_]=s*j*k*RA;D[ss_]=D[se_]-D[sk_];D[rr_]=sc==1?r:r*o;D[v2_]=r*RA*l;D[R_]=RA;D[su_]=s*j*(1-U);D[mu_]=c*c*s*l;
  D[AL_]=j*a_;D[A1_]=j*a1;D[aj_]=a11;D[aJ_]=j*a11;D[gJ_]=j*a2;D[w0_]=y/s;D[w1_]=a1/s;D[w2_]=a2/s;D[XY_]=x*y*om;D[Y2_]=jj*x*y*om;
  D[q11]=qq*a11*a11;D[qb]=qq*a2*a2;D[q22]=qq*a22*a22;D[S1]=qq*a2*a11;D[S2]=qq*a2*a22;D[X11]=h11*xs;D[X12]=h12*xs;D[X22]=h22*jj*xs;D[X1j_]=j*D[X11];D[X1J_]=jj*D[X11];D[X2j_]=j*D[X12];D[X2J_]=jj*D[X12];D[g11]=l*l*PS*h11*h11;D[g12]=l*l*PS*h12*h12;D[g22]=jj*PS*h22*h22;D[C1]=l*l*PS*h11*h12;D[C2]=PS*h12*h22;D[C3_]=PS*h11*h22;D[ep_]=j*U*P0*(l*(a11*h11+a2*h12)+j*(a2*h12+a22*h22));D[th_]=j*ka0*T;
  D[W_]=j*qq*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22));D[tau_]=j*(l*(a11*a11+a2*a2)+j*(a2*a2+a22*a22));D[h_]=j*PS*(l*(h11*h11+h12*h12)+j*(h12*h12+h22*h22));D[N_]=j*2/s*(y*y+a1*a1+2*a2*a2);D[ec_]=(1-jj)/(1+jj);D[X2_]=D[ec_]*x*x*om;D[ps_]=r*RA/c*(sc==1?1:o);D[rb_]=r/k*(sc==1?j:om*j);D[Rk_]=RA/k;D[G1_]=g/c;
  double rh=sqrt(P0*s),w=ka*rh,o2v=sc==1?1:om,pv=sc==1?s/l:1,cd=C-jj*DD; D[om_]=w;D[rh_]=rh;D[oa_]=w*a11;D[ob_]=w*a22;D[og_]=w*a2;D[uw_]=U*w;D[t1_]=PS*l*a11*h11;D[t2_]=PS*j*a22*h22;D[t3_]=PS*l*h11*a2;D[t4_]=PS*l*h12*a22;D[t5_]=PS*l*h12*a11;D[t6_]=PS*j*h22*a2;D[t7_]=PS*l*h12*a2;D[t8_]=PS*l*h11*a22;D[t9_]=PS*j*h22*a11;D[HE_]=D[h_]-D[ep_];
  D[um_]=pv*U-o2v*cd;D[up_]=pv*U+o2v*cd;D[Dt_]=pv*U*(D[um_]*D[up_]-4*jj*o2v*o2v*b12*b21);D[tf_]=w*D[tau_]+j*P0*(h12*l*C+h22*j*b12-h11*l*b21-h12*j*DD);D[ot_]=w*D[tau_];D[pJ_]=b12;D[pP_]=b21; D[z0_]=Pl*jj*(6*l*g+l*T);D[z1_]=Pl*jj*D[g11];D[z2_]=Pl*D[g22];D[z3_]=Pl*jj*D[g12];D[zW_]=Pl*D[W_];
  double b_=sqrt(a1*a1+a2*a2),cs=b_>0?a1/b_:1,sn=b_>0?a2/b_:0,S0=(1-jj)/2,S1=(1+jj)/2,hq=jj*xs*(cs*h12-sn*(h11-h22)/2),hd=jj*xs*(cs*(h11-h22)/2+sn*h12),hs=jj*xs*(h11+h22),ip=sc==1?Zc/pv:Zc,U2=U*U; D[Bj_]=j*b_;D[cs_]=cs;D[sn_]=sn;D[hq_]=hq;D[hd_]=hd;D[hs_]=hs;D[HH_]=2*S1*hq-S0*sn*hs;D[Yj_]=ip*o2v*D[HH_];D[kz_]=j*(2*x-k*s)*(2*x-k*s)/s;D[k0_]=2*k*k*S1+D[tau_]+12*k*x*j+D[kz_];D[xs_]=j*x/s;
  D[u1_]=ip*hq*hq;D[u2_]=ip*hq*hs;D[u3_]=ip*hq*hd;D[u4_]=ip*hs*hd;D[u5_]=ip*hs*hs;D[u6_]=ip*hd*hd;D[Ka_]=qq*a_*a_;D[Kb_]=qq*b_*b_;D[oA_]=w*a_;D[oB_]=w*b_;D[jA_]=j*w*a_;D[jB_]=j*w*b_;D[j1_]=j*w*a1;D[jG_]=j*w*a2;D[P1_]=jj*(D[th_]-D[W_]-U2*w*w*(a11*a11+a2*a2+jj*(a22*a22+a2*a2)));D[RH_]=S0*S0*sn*sn*(D[h_]+jj*D[v2_])+2*S1*D[u1_]-2*S0*sn*D[u2_];
  double z[6]={1,1,1,1,1,1},p=D[p_],c1=1-C,d1=1-DD; 
  if(LB){ z[0]=sqrt(jj+D[Zc_]+U*U+C*C+b21*b21+fabs(1+D[be])+fabs(1-p)+D[q11]+D[qb]+D[g22]); D[be]+=1;D[AL_]+=.5;D[A1_]-=.5;D[tau_]-=1;D[N_]-=.5;D[w1_]-=.5;D[p_]=1-p;D[ca_]=fabs(D[be]);D[da_]=fabs(D[p_]); }
  else { D[Cc]=c1;D[Dd]=d1;D[ca_]=fabs(c1);D[da_]=fabs(d1);D[ua_]=fabs(D[su_]); double r2=D[be]*D[be]+D[q11]+D[qb]+D[g22]+b21*b21+D[ca_]+D[ua_], Sg=r2+2*D[M_]+4*D[g_]+D[T_v]+D[al]*D[al]+D[ga]*D[ga]+D[q22]+D[g11]+D[g12]+b12*b12+D[da_]; if(PM_==1&&!HM)Sg+=p; if(!(Sg>0))return false; z[0]=sqrt(Sg); if(HM)z[1]=sqrt(jj+D[Zc_]+(r2+(PM_==1?p:0))/Sg); double Tt=z[0]*z[1];
    if(PM_==2){z[2]=sqrt(p);z[3]=Tt/z[2];} if(BM==1){ z[4]=D[Bj_]/(Tt*z[2]); z[5]=Tt/(z[2]*z[4]); if(QH==1)z[5]/=z[1]; if(QH==2)z[1]/=z[5]; } if(PM_==2)D[U_]=D[p_]=0; }
  for(int i=0;i<VN;i++)for(int n=0;n<6;n++)if(OR[i][n])D[i]/=pow(z[n],OR[i][n]); D[t_]=z[0];if(HM)D[H_]=z[1];if(PM_==2){D[pi_]=z[2];D[kp_]=z[3];}if(BM==1){D[bt_]=z[4];D[qq_]=z[5];} (void)sg; return true; }
static vector<vector<double>> points(const char*fn){ vector<vector<double>> Q; FILE*f=fopen(fn,"r"); while(f){ vector<double> q(15); int i=0; while(i<15&&fscanf(f,"%lf",&q[i])==1)i++; if(i<15)break; Q.push_back(q);} if(f)fclose(f); return Q; }
int main(int ac,char**av){ HM=getenv("H2")!=nullptr; LB=getenv("LB")!=nullptr; if(getenv("PS"))PM_=atoi(getenv("PS")); if(getenv("BM"))BM=atoi(getenv("BM")); if(getenv("KMAX"))KMAX=atof(getenv("KMAX")); if(getenv("H0"))H0v=atof(getenv("H0")); if(getenv("QH"))QH=atoi(getenv("QH")); if(getenv("BIG")){BIG=1; if(!HM||PM_==1){puts("BIG only with H2=1, not with PS=1");return 1;}} if(QH&&!(HM&&PM_==2&&BM==1)){puts("QH only with PS=2 BM=1 H2=1");return 1;} if((BM&&HM&&!PM_)||(BM&&PM_==1)||(LB&&(HM||PM_||BM))){puts("BM only for s >= l without H2 or with PS=2; LB alone");return 1;} if(av[1][0]=='K'||av[1][0]=='P'||av[1][0]=='W')H0v=1e9; const int s1=PM_||LB?1:2,s2=s1;      // the s-charts of this option
  if(av[1][0]=='P'){ auto Q=points(av[2]); for(int sg=1;sg>=-1;sg-=2)for(int sc=s1;sc<=s2;sc++)for(int zc=1;zc<=2;zc++){ G.clear();R.clear();P.clear(); build(sg,sc,zc); vector<double> w(R.size(),0); int n=0; for(auto&q:Q){ if((q[0]>0)!=(sg>0))continue; double D[VN]; if(!letters(q.data(),sg,sc,zc,D))continue; n++; for(size_t i=0;i<R.size();i++){ double a=val(R[i].hi-1,D),b=mag(R[i].hi-1,D)+1e-300; if(R[i].ge)a=min(a,0.); w[i]=max(w[i],fabs(a)/b);} }
      printf("POINTS sign %+d s-chart %d Z-chart %d: %d points, relations with relative residual above 1e-6:",sg,sc,zc,n); int bad=0; for(size_t i=0;i<R.size();i++)if(w[i]>1e-6){printf(" %s(%d) %.1e",R[i].nm.c_str(),R[i].bit,w[i]);bad++;} printf(" | %d of %zu\n",bad,R.size()); } return 0; }
  if(av[1][0]=='T'){ build(atoi(av[2]),atoi(av[3]),atoi(av[4])); for(auto&r:R){ vector<string> z(r.hi-r.lo); for(int i=r.lo;i<r.hi;i++){ const Nd&q=G[i]; string&u=z[i-r.lo]; char b[40]; if(q.op=='v')u=NM[q.a]; else if(q.op=='c'){snprintf(b,40,"%.9g",q.c);u=b;} else if(q.op=='s')u="("+z[q.a-r.lo]+")^2"; else u="("+z[q.a-r.lo]+q.op+z[q.b-r.lo]+")"; } printf("%d %s: %s%s\n",r.bit,r.nm.c_str(),z.back().substr(0,900).c_str(),r.ge?" >= 0":""); } return 0; }
  if(av[1][0]=='A'){ if(fesetround(FE_UPWARD))return 1; srand(3); long bad=0,n=0; auto R1=[&]{ double u=(rand()/(double)RAND_MAX-.5)+(rand()/(double)RAND_MAX)*1e-9; return ldexp(u,rand()%20-10); };
    for(int q=0;q<1000000;q++){ volatile double a=R1(),b=R1(); if(a==0||b==0)continue; double x=a,y=b; Iv X1={-x,x},Y1={-y,y}; Iv m=mul(X1,Y1),d=dvd(X1,Y1),s=sqr(X1),w=add(X1,Y1); n++; bad+=!(fma(x,y,-m.h)<=0&&fma(-x,y,-m.n)<=0); bad+=!(fma(x,x,-s.h)<=0&&fma(-x,x,-s.n)<=0); if(y>0)bad+=!(fma(-d.h,y,x)<=0&&fma(-d.n,y,-x)<=0); else bad+=!(fma(d.h,y,-x)<=0&&fma(d.n,y,x)<=0); bad+=!(-w.n<=w.h&&(w.n+w.h)<=1e-15*(fabs(x)+fabs(y))+1e-300);
      double u=fabs(x),H=sqrt(u),nl=(-u)/sqrt(u); bad+=!(fma(-H,H,u)<=0&&fma(nl,nl,-u)<=0); }
    printf("ROUNDING self test: %ld samples, violations %ld\n",n,bad); return bad!=0; }
  // keep test.  'K': small boxes around the point must not be found empty.  'W' (new): random WIDE boxes that contain the point (ends at zero, at the start bound, at infinity); after the contraction the point must still be INSIDE.
  if(av[1][0]=='K'||av[1][0]=='W'){ const bool wide=av[1][0]=='W'; MASK=strtoul(av[3],0,0); if(fesetround(FE_UPWARD))return 1; double wd=atof(av[4]); auto Q=points(av[2]); srand(7); auto rn=[&]{return rand()/(double)RAND_MAX;}; int n=0,kept=0; for(int sg=1;sg>=-1;sg-=2)for(int sc=s1;sc<=s2;sc++)for(int zc=1;zc<=2;zc++){ G.clear();R.clear();P.clear();build(sg,sc,zc); for(auto&q:Q)for(int rep=0;rep<(wide?20:1);rep++){ if((q[0]>0)!=(sg>0))continue; double D[VN]; if(!letters(q.data(),sg,sc,zc,D))continue; if(!LB&&((sc==1)!=(q[2]/q[3]<=q[1]+sqrt(q[1]*q[1]-1))||!(D[Zc_]<=1)))continue; for(int i=0;i<VN;i++)Wt[i]=1; n++; Bx b; b.d=0; const double thick=wide?pow(10,-2.5*rn()):0;
        for(int i=0;i<VN;i++){double e=wd*(fabs(D[i])+1e-3); b.v[i]={-(D[i]-e),D[i]+e}; if(wide){ for(int side=0;side<2;side++){ double u=rn(),x=side?D[i]:-D[i],g=u<.12?INF:u<.24&&x<0?0:x+e+thick*rn()*(fabs(x)+(u<.4?1.:0)); (side?b.v[i].h:b.v[i].n)=max(g,x+e); } if(i==t_||i==H_||i==pi_||i==kp_||i==bt_||i==qq_)b.v[i].n=min(b.v[i].n,0.); } }
        bool ok=true; for(int z=0;z<6&&ok;z++)ok=contract(b); if(wide&&ok)for(int i=0;i<VN;i++){double e=.5*wd*(fabs(D[i])+1e-3); if(!(-b.v[i].n<=D[i]+e&&b.v[i].h>=D[i]-e))ok=false;} kept+=ok; } }
    printf("CONTROL%s points %s mask %x box %g: tested %d kept %d\n",wide?" (wide boxes, point inside)":"",av[2],MASK,wd,n,kept); return 0; }
  if(av[1][0]=='S'){ Bx r; start(r,atoi(av[2]),0,atof(av[3])); for(int i=0;i<VN;i++)if(r.v[i].n<INF||r.v[i].h<INF)printf("START %s %.17g %.17g\n",NM[i],-r.v[i].n,r.v[i].h); return 0; }      // the start box as it is used, for startbox.py
  int sg=atoi(av[1]),sc=atoi(av[2]),zc=atoi(av[3]); double k0=atof(av[4]),k1=atof(av[5]),cap=atof(av[6]); MASK=strtoul(av[7],0,0); if(sc!=s1||(LB&&zc!=2)||(HM&&zc!=2)){puts("this option does not belong to this chart");return 1;} if(fesetround(FE_UPWARD)){puts("no rounding control");return 1;} { volatile double a=1,b=3,m=-1; if(!(a/b>-(m/b))){puts("rounding is not upward");return 1;} }
  build(sg,sc,zc); Bx r; start(r,sg,k0,k1);
  if(getenv("BOX")){ string q=getenv("BOX"); puts("TEST ONLY: letters restricted by BOX"); size_t i=0; while(i<q.size()){ size_t e=q.find(',',i); if(e==string::npos)e=q.size(); string w=q.substr(i,e-i); size_t c=w.find('='); double a,b; bool f=false; if(c!=string::npos&&sscanf(w.c_str()+c+1,"%lf:%lf",&a,&b)==2)for(int m=0;m<VN;m++)if(w.substr(0,c)==NM[m]){r.v[m].n=min(r.v[m].n,-a);r.v[m].h=min(r.v[m].h,b);f=true;} if(!f){puts("BOX: unknown letter");return 1;} i=e+1; } }
  if(getenv("JR")){ double a=0,b=1; if(sscanf(getenv("JR"),"%lf:%lf",&a,&b)!=2){puts("JR");return 1;} r.v[j_].n=min(r.v[j_].n,-a); r.v[j_].h=min(r.v[j_].h,b); printf("(j restricted to %.17g:%.17g) ",a,b); } if(BM&&!PM_&&-r.v[j_].n<.5){puts("BM for s >= l needs JR with j >= 0.5");return 1;}
  if(getenv("CUT"))CUT=atof(getenv("CUT")); if(CUT>0&&(HM||LB||zc!=2)){puts("CUT only for Z-chart 2 without H2, LB");return 1;}
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; auto show=[&](const Bx&b){printf("   box:");for(int i=0;i<VN;i++){ double lo=-b.v[i].n,hi=b.v[i].h; if(lo==-INF&&hi==INF)continue; if(fabs(lo)<1e-6&&fabs(hi)<1e-6)continue; printf(" %s=%.3g:%.3g",NM[i],lo,hi);}puts("   (letters not printed are within 1e-6 of 0 or have no bound)");};
  char hd[200]; snprintf(hd,200,"nil sign %+d s-chart %d Z-chart %d t %.17g:%.17g mask %x",sg,sc,zc,k0,k1,MASK);
  if(ac>8){ srand(atoi(av[8])); double tot=0;long np=0,st=0,bx=0;int md=0; while(el()<cap){ Bx b=r,p,q; double w=1,est=0; np++; while(true){est+=w;bx++; if(!contract(b))break; if(CUT>0&&incut(b))break; if(b.d>90||!split(b,p,q)){st++;if(st<4)show(b);break;} w*=2; b=(rand()&1024)?p:q;} md=max(md,b.d); tot+=est; } printf("SAMPLE %s: dives %ld estimated boxes %.3g stuck %ld depth %d, %.3g boxes/s\n",hd,np,tot/np,st,md,bx/el()); return 0; }
  const long UM=getenv("UMAX")?atol(getenv("UMAX")):12;      // JR: the caller must cover [0,1]
  long cutn=0; vector<Bx> S{r}; long n=0,left=0; int md=0; bool to=false; Bx ex=r; while(!S.empty()){ Bx b=S.back(),p,q; S.pop_back(); n++; if((n&255)==0&&el()>cap){to=true;ex=b;break;} md=max(md,b.d); if(!contract(b))continue; if(CUT>0&&incut(b)){cutn++;continue;} if(b.d>300||!split(b,p,q)){ex=b;printf("UNDECIDED BOX %ld depth %d",left+1,b.d);show(b);if(++left>=UM)break;continue;} S.push_back(p);S.push_back(q); }
  printf("%s %s cut %g: boxes %ld depth %d open %zu undecided %ld in the cut %ld -> %s %.1f s\n",to?"TIME":"RESULT",hd,CUT,n,md,S.size(),left,cutn,(!to&&!left&&S.empty())?"EMPTY":"not decided",el()); if(to)show(ex); }
