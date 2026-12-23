// Branch and prune (interval constraint propagation, outward rounded doubles) for the block sector, k > 0, WITH the flux relations.  All letters divided by P, P itself in (0,PM] (chart 1) or u = 1/P in [0,1/PM] (chart 2).
// Every relation is one expression graph; forward evaluation, intersection with the required value, backward projection.  A box is removed only if some interval becomes empty.  All modes use the same graph (switch = bit list of relations).
// use: hc chart k0 k1 seconds mask [seed]        with a seed: random diving (estimate of the number of boxes);  hc P file : point control (true solutions)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <vector>
#include <string>
#include <chrono>
using namespace std; static const double INF=INFINITY;
static inline double st(double x,int s){int64_t u;memcpy(&u,&x,8);u+=s;memcpy(&x,&u,8);return x;}
static inline double dn(double x){ if(x==0)return -4.9406564584124654e-324; if(isinf(x))return x>0?1.7976931348623157e308:x; return st(x,x>0?-1:1);} static inline double up(double x){return -dn(-x);}
struct I{double l,h;}; static inline double mi(double a,double b){return a<b?a:b;} static inline double ma(double a,double b){return a>b?a:b;}
static inline double pr(double a,double b){ return (a==0||b==0)?0:a*b; }
static inline I add(I a,I b){return{dn(a.l+b.l),up(a.h+b.h)};} static inline I sub(I a,I b){return{dn(a.l-b.h),up(a.h-b.l)};}
static inline I mul(I a,I b){double p=pr(a.l,b.l),q=pr(a.l,b.h),r=pr(a.h,b.l),s=pr(a.h,b.h);double lo=mi(mi(p,q),mi(r,s)),hi=ma(ma(p,q),ma(r,s));return{lo==0&&((a.l>=0&&b.l>=0)||(a.h<=0&&b.h<=0))?0:dn(lo),up(hi)};}
static inline I sq(I a){double p=a.l*a.l,q=a.h*a.h;if(a.l<=0&&a.h>=0)return{0,up(ma(p,q))};double l=dn(mi(p,q));return{l>0?l:0,up(ma(p,q))};}
static inline I quo(I z,I b){ // superset of { a : a*b in z }
 if(b.l>0||b.h<0){ double p=z.l/b.l,q=z.l/b.h,r=z.h/b.l,s=z.h/b.h; if(isnan(p)||isnan(q)||isnan(r)||isnan(s))return{-INF,INF}; return{dn(mi(mi(p,q),mi(r,s))),up(ma(ma(p,q),ma(r,s)))}; }
 if(b.l>=0&&b.h>0){ if(z.l>0)return{dn(z.l/b.h),INF}; if(z.h<0)return{-INF,up(z.h/b.h)}; } if(b.h<=0&&b.l<0){ if(z.l>0)return{-INF,up(z.l/b.l)}; if(z.h<0)return{dn(z.h/b.l),INF}; } return{-INF,INF}; }
enum{VAR,CON,ADD,SUB,MUL,SQR}; struct N{int op,a,b;I req;}; static vector<N> G; static vector<string> nm; static int NV=0; static unsigned MASK=~0u;
struct X{int i;}; static X mk(int op,int a,int b,I r={-INF,INF}){G.push_back({op,a,b,r});return{(int)G.size()-1};} static X var(const char*n){nm.push_back(n);NV++;return mk(VAR,0,0);} static X cn(double v){return mk(CON,0,0,{v,v});}
static X operator+(X a,X b){return mk(ADD,a.i,b.i);} static X operator-(X a,X b){return mk(SUB,a.i,b.i);} static X operator*(X a,X b){return mk(MUL,a.i,b.i);} static X S(X a){return mk(SQR,a.i,0);} static X operator*(double c,X a){return cn(c)*a;}
static void eq(int bit,X a,X b){ if(MASK>>bit&1){X d=a-b;G[d.i].req={0,0};} } static void ge(int bit,X a,X b){ if(MASK>>bit&1){X d=a-b;G[d.i].req={0,INF};} }
enum{k_,l_,i_,P_,u_,s_,U_,Ea,ra,E_,r_,g_,T_,W_,h_,x_,a_,w0,w1,w2,c_,d_,p1_,p2_,tau_,N_,Q1,Q2,Qb,h1,h2,ep_,th,e_,b12,b21,X1,X2,X3,R1,R2,VN}; static const char*VN_[]={"k","l","il","P","u","s","U","Ea","ra","E","r","g","T","W","eta","x","al","w0","w1","w2","c","d","pi1","pi2","tau","N","Q11","Q22","Qb","h1","h2","etap","th","e","b12","b21","X11","X12","X22","R1","R2"};
static int CH=1; static void build(){ vector<X> v; for(int i=0;i<VN;i++)v.push_back(var(VN_[i])); X k=v[k_],l=v[l_],il=v[i_],P=v[P_],u=v[u_],s=v[s_],U=v[U_],EA=v[Ea],RA=v[ra],E=v[E_],r=v[r_],g=v[g_],T=v[T_],W=v[W_],h=v[h_],x=v[x_],al=v[a_],y0=v[w0],y1=v[w1],y2=v[w2],c=v[c_],d=v[d_],p1=v[p1_],p2=v[p2_],tau=v[tau_],n=v[N_],q1=v[Q1],q2=v[Q2],qb=v[Qb],H1=v[h1],H2=v[h2],ep=v[ep_],t=v[th],e=v[e_]; X one=cn(1),two=cn(2);
 X k2=S(k),kk=one+k2,sg=.5*(l+il),sh=.5*(l-il),y=s*y0,a1=s*y1,a11=al+a1,a22=al-a1,be=S(s)*S(y2),l2=S(l),il2=S(il),A1=S(a11)+be,A2=S(a22)+be,K=k*sg,U2=S(U),U1=one-U,V=one-EA-k*RA,f=l*c+il*d,v2=l*(S(c)+p1)+il*(S(d)+p2),Y=4*(k*y+x*y0),G0=2*k+4*g+T;
 X B12=v[b12],B21=v[b21],x1=v[X1],x2=v[X2],x3=v[X3],S1=v[R1],S2=v[R2],a2=s*y2; bool c1=CH==1; auto pm=[&](X a){return c1?P*a:a;}; auto um=[&](X a){return c1?a:u*a;};      // chart 1: multiply by P, chart 2: the other side by 1/P
 eq(0,p1,S(B21)); eq(0,p2,S(B12)); eq(21,x1,(s*U-l*c+il*d)*a11-2*(il*(B12*a2))); eq(21,x3,(s*U+l*c-il*d)*a22-2*(l*(B21*a2))); eq(21,x2,(s*U)*a2-il*(B12*a22)-l*(B21*a11));
 eq(21,um(s*H1),pm(S(x1)+S(x2))); eq(21,um(s*H2),pm(S(x2)+S(x3))); eq(21,um(ep),pm(U*(l*(a11*x1+a2*x2)+il*(a2*x2+a22*x3)))); eq(22,S(S1),q1*qb); eq(22,S(S2),q2*qb); eq(22,S1*a22,S2*a11);
 eq(23,um(s*(l*(c*B21)+il*(d*B12)+4*a2+2*(a2*x)-(l*S1+il*S2))+4*(al*a2)),pm(cn(-1)*(x2*(l*x1+il*x3))));
 eq(0,l*il,one); eq(0,P*u,one); eq(0,EA,P*E); eq(0,RA,P*r); eq(0,E,u*EA); eq(0,r,u*RA); eq(0,e*sg,sh); eq(0,al,sg*x-sh*y); eq(0,a1,sg*y-sh*x); eq(0,l*a11+il*a22,2*x);
 eq(1,E*(two-EA)-r*RA,6*g+T+h+W); eq(2,s*(kk-U2),2*g+T+W+h+2*n); eq(3,T+tau+h+2*n,4*(g-al-k*x)); eq(4,k2*s+r*RA+4*(k*x),2*g+2*(k*(one-K))); eq(5,r,k*(f-s*U)); eq(5,c+d,2*V); eq(5,s*(U*U1)+f-v2,E+4*g+T+W);
 eq(6,2*(sg*kk)-4*k,8*g+2*T+v2+tau+h+W); eq(7,kk,l*(G0+Y)+l2*A1+(q2+qb)+l2*H1+S(d)+p2); eq(8,kk,il*(G0-Y)+il2*A2+(q1+qb)+il2*H2+S(c)+p1);
 eq(9,W,l*(q1+qb)+il*(q2+qb)); eq(9,tau,l*A1+il*A2); eq(9,h,l*H1+il*H2); eq(9,n,2*(s*(S(y0)+S(y1)+2*S(y2))));
 eq(10,s*(U*(U-one+EA-k*RA))+ep,t-W); eq(11,v2-f*V+h-ep,t-W); eq(12,S(t)*tau,S(T)*W); ge(13,(P*h)*(s*U2)*tau,S(ep));
 eq(14,k*(s*(S(U1)+k2-2*(k*(U*RA)))),E*(RA-k)+k*(r*RA)-2*(g*k)+2*(k*(h-ep+n))); eq(15,2*k-4*al,2*g+T+W+s*S(U1)+l*(S(one-c)+p1)+il*(S(one-d)+p2)+E*EA);
 eq(16,t,s*(kk-U*(one-EA+k*RA))-(2*g+T+h-ep+2*n)); 
 eq(17,2*(k*(s*(kk-U*(one+k*RA)))),E*(k*(one-EA)+RA)-6*(g*k)+2*(k*(h-ep))+4*(k*n));
 ge(18,l*kk-G0-4*(a1+al*y1),l*S(a11)+il*be+l*S(c)+il*p2+l*qb+il*q2); ge(18,il*kk-G0+4*(a1+al*y1),l*be+il*S(a22)+l*p1+il*S(d)+l*q1+il*qb);
 ge(19,cn(.3000001),cn(-1)*K); }                                     // 19: Theorem F (k <= 5/6);  20: Theorem D
static bool sweep(I*v){ static vector<I> z; int n=G.size(); z.resize(n); for(int i=0;i<n;i++){ const N&q=G[i]; I r; switch(q.op){case VAR:r=v[i];break;case CON:r=q.req;break;case ADD:r=add(z[q.a],z[q.b]);break;case SUB:r=sub(z[q.a],z[q.b]);break;case MUL:r=mul(z[q.a],z[q.b]);break;default:r=sq(z[q.a]);} r.l=ma(r.l,q.req.l);r.h=mi(r.h,q.req.h); if(!(r.l<=r.h))return false; z[i]=r; }
 auto cut=[&](int i,I a){ z[i].l=ma(z[i].l,a.l);z[i].h=mi(z[i].h,a.h);return z[i].l<=z[i].h;};
 for(int i=n-1;i>=NV;i--){ const N&q=G[i]; I r=z[i]; switch(q.op){case ADD:if(!cut(q.a,sub(r,z[q.b]))||!cut(q.b,sub(r,z[q.a])))return false;break;case SUB:if(!cut(q.a,add(r,z[q.b]))||!cut(q.b,sub(z[q.a],r)))return false;break;case MUL:if(!cut(q.a,quo(r,z[q.b]))||!cut(q.b,quo(r,z[q.a])))return false;break;
   case SQR:{ if(r.h<0)return false; double R=up(sqrt(r.h)),L=r.l>0?dn(sqrt(r.l)):0; I a={-R,R}; if(z[q.a].l>-L)a.l=L; if(z[q.a].h<L)a.h=-L; if(!cut(q.a,a))return false; } } }
 for(int i=0;i<NV;i++)v[i]=z[i]; return true; }
struct B{I v[VN];int d;}; static double W0[VN];
static bool contract(B&b){ for(int q=0;q<6;q++){ double a=0; I o[VN]; memcpy(o,b.v,sizeof o); if(!sweep(b.v))return false; for(int i=0;i<VN;i++){double p=o[i].h-o[i].l,n=b.v[i].h-b.v[i].l; if(p>0&&W0[i]>0)a=ma(a,(p-n)/(p+.01/W0[i]));} if(a<.15)break; } return true; }
static bool split(const B&b,B&x,B&y){ int j=-1;double g=1e-7;for(int i=0;i<VN;i++){double w=(b.v[i].h-b.v[i].l)*W0[i]; if(w>g){g=w;j=i;}} if(j<0)return false; double m=b.v[j].l+(b.v[j].h-b.v[j].l)/2; x=y=b; x.v[j].h=m;y.v[j].l=m;x.d=y.d=b.d+1; return true; }
int main(int ac,char**av){ B r; r.d=0; auto set=[&](int i,double l,double h,double w){r.v[i]={l,h};W0[i]=w;}; bool pt=av[1][0]=='P'; int ch=pt?1:atoi(av[1]); double k0=pt?1e-3:atof(av[2]),k1=pt?1:atof(av[3]),cap=pt?5:atof(av[4]); if(!pt)MASK=strtoul(av[5],0,0); else if(ac>4)MASK=strtoul(av[4],0,0); CH=ch; build(); const double PM=2; double M0=1/k0+14, sm=up(M0/k0)*(1+1e-12), lm; { double sgm=mi(.3000001/k0,1e9); lm=sgm+sqrt(sgm*sgm-1); lm*=1+1e-9; } if(pt)lm=60;
 set(k_,-k1,-k0,3);set(l_,1,lm,2);set(i_,1/lm-1e-12,1,2);if(ch==1){set(P_,0,PM,.7);set(u_,1/PM,INF,0);}else{set(P_,PM,INF,0);set(u_,0,1/PM,1.5);} if(pt){set(P_,0,INF,0);set(u_,0,INF,0);} set(s_,0,sm,.6);set(U_,-1.5,1.5,1);set(Ea,0,2,1);set(ra,-1,1,1.2);set(E_,0,sm/4+lm,.3);set(r_,-(1.5*M0+10)*(k1/k0),(1.5*M0+10)*(k1/k0),.2);set(g_,0,2*lm,1);set(T_,0,4*lm,.5);set(W_,0,4*lm,.4);set(h_,0,4*lm,.4);set(x_,-5.5,5.5,1);set(a_,-60*lm,0,.4);set(w0,-.75,.75,1);set(w1,-.75,.75,1);set(w2,-.75,.75,.6);r.v[w2].l=0;set(c_,-4,4,.6);set(d_,-4,4,.6);set(p1_,0,16,.2);set(p2_,0,16,.2);set(tau_,0,4*lm,.4);set(N_,0,sm,.2);
 for(int i:{Q1,Q2,Qb,h1,h2})set(i,0,4*lm*lm,0);set(ep_,-1e15,1e15,0);set(th,-1e15,1e15,.1);set(e_,0,1,0);set(b12,-4,4,.5);set(b21,-4,4,.5);for(int i:{X1,X2,X3})set(i,-1e15,1e15,0);for(int i:{R1,R2})set(i,-4*lm*lm,4*lm*lm,0);
 if(getenv("QFILE")){ FILE*f=fopen(getenv("QFILE"),"r"); double q[15]; int n=0,in=0,kept=0; while(true){int j=0;while(j<15&&fscanf(f,"%lf",q+j)==1)j++;if(j<15)break; double k=q[0],sg=q[1],l=sg+sqrt(sg*sg-1),P=q[3]; if(fabs(k)<k0||fabs(k)>k1||(ch==1)!=(P<=PM))continue; n++; B b=r; double vals[][2]={{k_,k},{l_,l},{s_,q[2]/P},{U_,q[10]},{g_,q[4]/P},{T_,q[5]/P},{x_,q[7]/P},{a_,q[6]/P},{w2,fabs(q[8])/q[2]},{c_,q[11]+q[12]},{d_,q[11]-q[12]},{b12,(q[8]<0?-1:1)*(q[13]+q[14])},{b21,(q[8]<0?-1:1)*(q[13]-q[14])}}; bool ok=true; for(auto&p:vals){double w=1e-7*(fabs(p[1])+1e-3);I&z=b.v[(int)p[0]];z.l=ma(z.l,p[1]-w);z.h=mi(z.h,p[1]+w);ok=ok&&z.l<=z.h;} {I&z=b.v[ch==1?P_:u_];double t=ch==1?P:1/P;z.l=ma(z.l,t*(1-1e-7));z.h=mi(z.h,t*(1+1e-7));ok=ok&&z.l<=z.h;} in+=ok; for(int z=0;z<30&&ok;z++)ok=sweep(b.v); kept+=ok; } printf("START BOX control k<0 chart %d |k| %.17g:%.17g mask %x: %d points with L > 0 of the shortened list, inside the start box %d, kept %d\n",ch,k0,k1,MASK,n,in,kept); return 0; }
 if(pt){ FILE*f=fopen(av[2],"r"); double q[15],dl=atof(av[3]); int n=0,kept=0; while(true){int j=0;while(j<15&&fscanf(f,"%lf",q+j)==1)j++;if(j<15)break; B b=r; double k=q[0],sg=q[1],l=sg+sqrt(sg*sg-1),P=q[3]; if(k>0)continue; double vals[][2]={{k_,k},{l_,l},{P_,P},{s_,q[2]/P},{U_,q[10]},{g_,q[4]/P},{T_,q[5]/P},{x_,q[7]/P},{a_,q[6]/P},{w2,fabs(q[8])/q[2]},{c_,q[11]+q[12]},{d_,q[11]-q[12]},{b12,(q[8]<0?-1:1)*(q[13]+q[14])},{b21,(q[8]<0?-1:1)*(q[13]-q[14])}}; b.v[b12]=b.v[b21]=b.v[R1]=b.v[R2]={-1e6,1e6}; for(int i:{l_,i_,s_,E_,r_,g_,T_,W_,h_,x_,a_,c_,d_,p1_,p2_,tau_,N_,Q1,Q2,Qb,h1,h2})b.v[i]={(i==E_||i==r_||i==x_||i==a_||i==c_||i==d_||i==g_)?-1e6:0,1e6}; b.v[Ea]={-1e3,1e3};b.v[ra]={-1e3,1e3};
   for(auto&p:vals){double w=dl*(fabs(p[1])+1e-3);b.v[(int)p[0]]={p[1]-w,p[1]+w};} bool ok=true;for(int z=0;z<30&&ok;z++)ok=sweep(b.v);n++;kept+=ok;} printf("POINT control, relative box %g, mask %x: %d true solutions with L < 0, kept %d\n",dl,MASK,n,kept); return 0; }
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; auto show=[&](const B&b){printf("   box:");for(int i=0;i<VN;i++)if(W0[i]>0)printf(" %s %.3g:%.3g",VN_[i],b.v[i].l,b.v[i].h);puts("");};
 if(ac>6){ srand(atoi(av[6])); double tot=0;long np=0,ch_=0,bx=0;int md=0;while(el()<cap){B b=r,p,q;double w=1;np++;double est=0;while(true){est+=w;bx++;if(!contract(b))break;if(!split(b,p,q)||b.d>120){ch_++;if(ch_<4)show(b);break;}w*=2;b=(rand()&1024)?p:q;}if(b.d>md)md=b.d;tot+=est;} printf("SAMPLE k<0 chart %d |k| %.17g:%.17g mask %x: dives %ld, estimated boxes %.3g, stuck %ld, depth %d, %.2g boxes/s\n",ch,k0,k1,MASK,np,tot/np,ch_,md,bx/el()); return 0; }
 vector<B> Z{r};long k=0,left=0;int md=0;bool to=false;B ex=r;while(!Z.empty()){B b=Z.back(),p,q;Z.pop_back();k++;if((k&255)==0&&el()>cap){to=true;ex=b;break;}if(b.d>md)md=b.d;if(!contract(b))continue;if(b.d>110||!split(b,p,q)){ex=b;if(++left>3)break;continue;}Z.push_back(p);Z.push_back(q);}
 printf("%s k<0 chart %d |k| %.17g:%.17g mask %x: boxes %ld depth %d open %zu undecided %ld -> %s %.1f s\n",to?"TIME":"RESULT",ch,k0,k1,MASK,k,md,Z.size(),left,(!to&&!left&&Z.empty())?"EMPTY":"not decided",el()); if(left||to)show(ex); }
