// Rank two, program 1: interval search for the system of Lemma 26 (d a common eigenvector of Q and P, F0=1).
// Letters |k|, |g|, p, n2, n3, e=1-h, R, S, t, y=beta^2, o=|O|; s2, s3 are the signs of k, g.  Every bound is moved outward by at least one unit in the last place.
// A box is discarded by a consequence of the equations (nat) or by a linear combination of them that has no zero in the box (lin); otherwise it is divided.
// usage: rank2_first seconds minwidth  (22 numbers: start box)  s2 s3  [5 constants]       search; the constants are added to the equations Z2, Q1, Q2, Q3, Z3 (controls), default 0
//        rank2_first follow file s2 s3      control: each line has the 11 letters (h in place of e) and the 5 constants of a point; the box that contains the point must survive all cuts
// -DFLAWED: an earlier version of one cut, which forced xi2 >= 1; the controls must reject it
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <ctime>
#include <cstring>
using namespace std; const int N=11; const double INF=1e300;
struct I{double l,u;}; static inline double dn(double x){return x-fabs(x)*2.3e-16-1e-300;} static inline double up(double x){return x+fabs(x)*2.3e-16+1e-300;}
static inline I C(double x){return {x,x};} static inline I operator+(I a,I b){return {dn(a.l+b.l),up(a.u+b.u)};} static inline I operator-(I a,I b){return {dn(a.l-b.u),up(a.u-b.l)};} static inline I operator-(I a){return {-a.u,-a.l};}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.u,r=a.u*b.l,s=a.u*b.u;return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I sq(I a){double p=a.l*a.l,q=a.u*a.u;if(a.l<=0&&a.u>=0)return {0,up(max(p,q))};return {dn(min(p,q)),up(max(p,q))};} static inline I inv(I a){return {dn(1/a.u),up(1/a.l)};} static inline I operator/(I a,I b){return a*inv(b);}
static inline I rt(I a){return {max(0.0,dn(sqrt(max(0.0,a.l)))),up(sqrt(max(0.0,a.u)))};} static inline bool z(I a){return a.l<=0&&a.u>=0;} static inline I cap(I a,I b){return {max(a.l,b.l),min(a.u,b.u)};} static inline bool em(I a){return !(a.l<=a.u);}
struct A{I v;I g[N];}; static inline A K_(double x){A r;r.v=C(x);for(auto&q:r.g)q=C(0);return r;}
#define F for(int i=0;i<N;i++)
static A operator+(const A&a,const A&b){A r;r.v=a.v+b.v;F r.g[i]=a.g[i]+b.g[i];return r;} static A operator-(const A&a,const A&b){A r;r.v=a.v-b.v;F r.g[i]=a.g[i]-b.g[i];return r;} static A operator*(const A&a,const A&b){A r;r.v=a.v*b.v;F r.g[i]=a.g[i]*b.v+a.v*b.g[i];return r;}
static A S2(const A&a){A r;r.v=sq(a.v);I d=C(2)*a.v;F r.g[i]=d*a.g[i];return r;} static A iv(const A&a){A r;r.v=inv(a.v);I d=-sq(r.v);F r.g[i]=d*a.g[i];return r;} static A R2(const A&a){A r;r.v=rt(a.v);I d=C(.5)*inv(r.v);F r.g[i]=d*a.g[i];return r;}
static A cm(double c,const A&a){A r;r.v=C(c)*a.v;F r.g[i]=C(c)*a.g[i];return r;}
typedef vector<I> B; double SA=1,SB=1; I dl[5]={{0,0},{0,0},{0,0},{0,0},{0,0}}; /* constants of Z2,Q1,Q2,Q3,Z3 */ const int NF=11;

const char*NM[N]={"k","ka","p","n2","n3","e","R","S","t","y","o"};
static inline I m0(I a){a.l=max(a.l,0.0);return a;} 
// positive root of D z^2 - 2 B z - C0 = 0, B,C0>=0, D>0 : z = (B+sqrt(B^2+D C0))/D, increasing in B, C0, decreasing in D
static inline I root(I D,I Bq,I C0){ I r; if(em(Bq)||em(C0))return {INF,-INF}; if(D.u<=0){ if(Bq.l>=0&&C0.l>=0)return {INF,-INF}; return {0,INF}; } r.l=0; if(C0.l>=0){I a=(C(Bq.l)+rt(sq(C(Bq.l))+C(D.u)*C(C0.l)))/C(D.u); r.l=max(a.l,0.0);} if(D.l>0){I b=(C(Bq.u)+rt(sq(C(Bq.u))+C(D.l)*C(max(C0.u,0.0))))/C(D.l);r.u=b.u;if(sq(C(Bq.u)).u+up(up(D.l*C0.u))<0&&Bq.u<=0)return {INF,-INF};} else r.u=INF; return r;}
static const I ONE={1-1e-15,1+1e-15};
bool nat(I*x){ I o1=C(1); for(int rep=0;rep<4;rep++){ double w0=0;F w0+=x[i].u-x[i].l; I&k=x[0],&ka=x[1],&p=x[2],&n2=x[3],&n3=x[4],&e=x[5],&R=x[6],&S=x[7],&t=x[8],&y=x[9],&o=x[10];
#define CUT(v,e) {I q_=(e); v=cap(v,q_); if(em(v))return true;}

 I K=sq(k),n=sq(ka),a=sq(p),b=sq(n2),c=sq(n3),h=o1-e,E=e*(C(2)-e),L=m0(e*t*C(1/18.)*ONE),K1=o1+K,V=h-K*R,vp=V*inv(K1),yv=y*vp,X1=V-n*S,X2=V+n*S,B_=o1+y,D=o1+K+n*B_;

#ifdef FLAWED
 X2=cap(X2,rt(o1+n*B_));
#else
 X2=cap(X2,{0,rt(o1+n*B_).u});
#endif
 X1=cap(X1,{-1,1}); X2=m0(X2); if(em(X2)||em(X1))return true; I A1=(R+S-yv)*C(.5),A2=m0((t-h-S-yv)*C(.5)),A3=(t-h-R)*C(.5); if(A2.u<A2.l)return true; A1=cap(A1,a*X1);A2=cap(A2,b*X2); if(em(A1)||em(A2))return true;
 I q2=K*sq(R)+n*sq(S),ny=m0(y*n*(a+b)),L4=C(4)*L; I sig=E-q2-ny-C(6)*L; sig=cap(sig,{0,L4.u}); if(em(sig))return true; I W=m0(L4-sig); if(W.u<=0)return true;
 { I hd=E-q2-ny; if(hd.u<=0)return true; if(e.l>0){ CUT(t,(I{dn(1.79999999*max(hd.l,0.0)/e.u),up(3.0000001*hd.u/e.l)})); } }
 CUT(o,(I{0,rt(sig).u})); I om=sq(o),T=cap(sig-om,{0,L4.u}); if(em(T))return true; I L4T=m0(L4-T); L4T=cap(L4T,W+om); if(em(L4T))return true;
 I kb=C(6)*L+sig+n*sq(S)+n*(a+b)*B_+K*sq(h+R)*inv(K1); kb=cap(kb,o1+n*(a+b)-V*vp); if(em(kb)||kb.u<=0)return true; kb=m0(kb); { double yu=kb.l>0?up(W.u/kb.l):INF, yl=dn(W.l/kb.u); CUT(y,(I{max(yl,0.0),yu})); }
 I g=h+K*R-n*S,den=m0(A3*g+W); if(em(den)||den.u<=0)return true; I s3=sq(A3); if(s3.l>0){den=cap(den,{c.u>0?dn(s3.l/c.u):0,INF});} if(c.l>0)den=cap(den,{0,up(s3.u/c.l)}); if(em(den))return true;
 { double cl=dn(s3.l/den.u),cu=den.l>0?up(s3.u/den.l):INF; I q=rt({max(cl,0.0),cu}); CUT(n3,q); c=sq(n3);}
 // t definition
 I a1=m0(a*sq(X1)),b1=m0(A2*X2); b1=cap(b1,b*sq(X2)); if(em(b1))return true; I td=o1+L4+sig+y+a1+b1+den; CUT(t,td);
 // roots
 I ks=C(SA)*k,kt=C(SB)*ka; I d1=e+K*R+n*S,d2=e+K*R-n*S; d1=d1*(C(2)-d1); d2=d2*(C(2)-d2); I J4=C(-4)*ks*kt*n2*n3; I Dm1=cap(D-sq(X1),d1+K+n*B_); if(em(Dm1))return true;
 { CUT(p,root(d1,C(0),C(2)*L+T+(K+n)*(b+c)+J4+K*y*sq(vp)+n*y*b+q2+dl[1]-dl[0]-dl[4])); }
 CUT(n2,root(d2+n*B_,C(0),C(6)*L+K*(a+c+y*sq(vp)+sq(R))+dl[2]-dl[0])); CUT(n2,root(d2+K+n*B_,ks*(p+kt*n3),C(8)*L+dl[2]));
 CUT(p,root(Dm1,ks*n2+kt*n3,C(8)*L+dl[1])); CUT(n2,root(D,ks*(p+kt*n3),b1+C(8)*L+dl[2])); CUT(n2,root(o1+n*B_,C(0),b1+C(6)*L+K*(a+c+y*sq(vp)+sq(R))+dl[2]-dl[0])); CUT(n3,root(o1+K+n,kt*(p+ks*n2),den+C(6)*L+om+dl[3])); CUT(n3,root(K1,C(0),den+C(2)*L+sig+n*B_*(a+b)+n*sq(S)+dl[3]-dl[4]));
 a=sq(p);b=sq(n2);c=sq(n3); CUT(k,root(a+b+c+sq(R)+y*sq(vp),C(SA)*n2*(p+kt*n3),C(2)*L+dl[0])); ks=C(SA)*k; CUT(ka,root((a+b)*B_+c+sq(S),C(SB)*n3*(p+ks*n2),L4T+dl[4])); ks=C(SA)*k;kt=C(SB)*ka; K=sq(k);n=sq(ka);
 // off roots: k n2 + ka n3 = (p(D-X1^2) - 8L/p)/2
 if(p.l>0){ I q=(p*Dm1-(C(8)*L+dl[1])*inv(p))*C(.5); I u=C(SA)*(q-kt*n3); if(u.u<=0)return true; if(k.l>0)CUT(n2,(I{max(0.0,dn(u.l/(u.l>0?k.u:k.l))),up(u.u/k.l)})); u=C(SB)*(q-C(SA)*k*n2); if(u.u<=0)return true; if(ka.l>0)CUT(n3,(I{max(0.0,dn(u.l/(u.l>0?ka.u:ka.l))),up(u.u/ka.l)})); }
 a=sq(p);b=sq(n2);c=sq(n3);
 // linear in R, S, h, t
 V=h-K*R; { I d=o1+C(2)*a*K; CUT(R,(C(2)*a*(h-n*S)+yv-S)*inv(d)); d=o1+C(2)*a*n; CUT(S,(C(2)*a*(h-K*R)+yv-R)*inv(d)); d=o1+C(2)*b*n; CUT(S,(t-h-yv-C(2)*b*(h-K*R))*inv(d)); if(a.l>0)CUT(e,o1-(K*R+n*S+(R+S-yv)*inv(C(2)*a))); d=o1+C(2)*b; CUT(e,o1-(t-S-yv+C(2)*b*(K*R-n*S))*inv(d)); }
 CUT(t,h+S+yv+C(2)*b*cap(X2,h-K*R+n*S)); 
 // To = (4L-T) ka n3 ; W kb = o^2 den
 { I G=ka*n3; I l=T*o, r=L4T*G; if(l.l>r.u||r.l>l.u)return true; I l2=W*kb,r2=sq(o)*den; if(l2.l>r2.u||r2.l>l2.u)return true; if(den.u<INF&&den.u>0&&l2.l>0)CUT(o,(I{rt(C(dn(l2.l/den.u))).l,INF})); if(den.l>0)CUT(o,(I{0,rt(C(up(l2.u/den.l))).u})); 
   // T(G+o)=4L G -> o=G(4L-T)/T
   I T2=L4*G; if((G+o).l>0){I tt=T2*inv(G+o); I s2=tt+sq(o); if(s2.l>sig.u||s2.u<sig.l)return true;} }
 double w1=0;F w1+=x[i].u-x[i].l; if(w1>.9*w0)break; } return false;}
void eqs(const I*x,A*f){ A q[N]; F{q[i].v=x[i];for(int j=0;j<N;j++)q[i].g[j]=C(i==j);} A&k=q[0],&ka=q[1],&p=q[2],&n2=q[3],&n3=q[4],&e=q[5],&R=q[6],&S=q[7],&t=q[8],&y=q[9],&o=q[10]; A o1=K_(1),K=S2(k),n=S2(ka),a=S2(p),b=S2(n2),c=S2(n3);
 A h=o1-e,L=cm(1/18.,e*t),V=h-K*R,X1=V-n*S,X2=V+n*S,vp=V*iv(o1+K),yv=y*vp,B_=o1+y,D=o1+K+n*B_; A A3=cm(.5,t-h-R),q2=K*S2(R)+n*S2(S),ab=n*(a+b); A sg=e*(K_(2)-e)-cm(6,L)-q2-y*ab,W=cm(4,L)-sg,g=h+K*R-n*S,den=A3*g+W,om=S2(o),T=sg-om,L4T=cm(4,L)-T;
 A x2=cm(SA,k*p*n2),x3=cm(SB,ka*p*n3),J=cm(SA*SB,k*ka*n2*n3),kb=o1+ab-V*vp;
 f[0]=cm(2,a*X1)-R-S+yv; f[1]=cm(2,b*X2)-t+h+S+yv; f[2]=c*den-S2(A3); f[3]=K*(a+b+c+S2(R)+y*S2(vp))-cm(2,L)-cm(2,x2)-cm(2,J); f[4]=a*(D-S2(X1))-cm(8,L)-cm(2,x2)-cm(2,x3); f[5]=b*(D-S2(X2))-cm(8,L)-cm(2,x2)-cm(2,J);
 f[6]=c*(o1+K+n)-den-cm(6,L)-om-cm(2,x3)-cm(2,J); f[7]=n*((a+b)*B_+c+S2(S))-L4T-cm(2,x3)-cm(2,J); f[8]=W-y*kb; f[9]=W*kb-om*den; f[10]=T*o-L4T*ka*n3; f[3].v=f[3].v-dl[0];f[4].v=f[4].v-dl[1];f[5].v=f[5].v-dl[2];f[6].v=f[6].v-dl[3];f[7].v=f[7].v-dl[4];}
bool lin(const I*x,double*infl){ A f[NF],fm[NF]; eqs(x,f); I m[N];double r[N];F{double c=.5*(x[i].l+x[i].u);m[i]=C(c);r[i]=max(up(c-x[i].l),up(x[i].u-c));} eqs(m,fm);
 double M[NF][NF+1]; double Jm[NF][N],fv[NF],sc[NF]; for(int a=0;a<NF;a++){fv[a]=.5*(fm[a].v.l+fm[a].v.u);sc[a]=1e-300;F{Jm[a][i]=.5*(f[a].g[i].l+f[a].g[i].u);sc[a]+=max(fabs(f[a].g[i].l),fabs(f[a].g[i].u))*r[i];}}
 F{infl[i]=0;for(int a=0;a<NF;a++)infl[i]+=max(fabs(f[a].g[i].l),fabs(f[a].g[i].u))*r[i]/sc[a];}
 auto test=[&](const double*l){I s=C(0);for(int a=0;a<NF;a++)s=s+C(l[a])*fm[a].v;double w=0;F{I g=C(0);for(int a=0;a<NF;a++)g=g+C(l[a])*f[a].g[i];w=up(w+up(max(fabs(g.l),fabs(g.u))*r[i]));}return s.l>w||s.u<-w;};
 for(int a=0;a<NF;a++){double w=0;F w=up(w+up(max(fabs(f[a].g[i].l),fabs(f[a].g[i].u))*r[i]));if(fm[a].v.l>w||fm[a].v.u<-w)return true;}
 for(double reg:{1e-3,3e-2}){ for(int a=0;a<NF;a++){for(int b=0;b<NF;b++){double s=0;F s+=Jm[a][i]*Jm[b][i]*r[i]*r[i];M[a][b]=s/(sc[a]*sc[b])+(a==b?reg:0);}M[a][NF]=fv[a]/sc[a];} bool ok=true;
  for(int i=0;i<NF&&ok;i++){int k=i;for(int j=i+1;j<NF;j++)if(fabs(M[j][i])>fabs(M[k][i]))k=j;if(k!=i)for(int j=0;j<=NF;j++)swap(M[i][j],M[k][j]);if(fabs(M[i][i])<1e-300){ok=false;break;}for(int j=0;j<NF;j++)if(j!=i){double c=M[j][i]/M[i][i];for(int l=i;l<=NF;l++)M[j][l]-=c*M[i][l];}}
  if(ok){double l[NF];for(int a=0;a<NF;a++)l[a]=M[a][NF]/M[a][a]/sc[a];if(test(l))return true;} }
 return false;}
double W0[N]={1,1,2,2,2,1,4,4,3,.7,.5};
double wid(I v,int i){ double d=v.u-v.l; if(i==5)return d/max(v.u,1e-300); return d/max(W0[i],.5*max(fabs(v.l),fabs(v.u))*(i<2||i>8?0:1)); }
double mid(I v,int j=0){ if(j==5&&v.l>0&&v.u>1.5*v.l)return sqrt(v.l*v.u); double l=v.l,u=v.u; if(l>=0&&u>4*max(l,1.0))return l<.5?(u>16?sqrt(u)*.5:.5*u):sqrt(l*u); if(u<=0&&-l>4*max(-u,1.0))return -mid({-u,-l}); return .5*(l+u);}
int follow(int ac,char**av){ SA=atof(av[3]);SB=atof(av[4]); FILE*fp=fopen(av[2],"r"); double v[16]; long np=0,bad=0,steps=0,small=0; double fm=0; for(;;){ for(int i=0;i<16;i++)if(fscanf(fp,"%lf",v+i)!=1)goto end; np++; for(int i=0;i<5;i++)dl[i]={dn(dn(v[11+i])),up(up(v[11+i]))};
  { I q[N];A f[NF];F q[i]=C(i==5?1-v[i]:v[i]);eqs(q,f);for(int a=0;a<NF;a++)fm=max(fm,max(fabs(f[a].v.l),fabs(f[a].v.u))); }
  B b(N);double hi[N]={20,20,5e3,1e4,1e4,1,4e4,4e4,40,.99,4};F b[i]={(i==6||i==7)?-hi[i]:0,hi[i]};b[8].l=1;b[5].l=1e-9;v[5]=1-v[5]; bool ok=true; auto in=[&]{F if(v[i]<b[i].l-1e-11*(1+fabs(v[i]))||v[i]>b[i].u+1e-11*(1+fabs(v[i])))return false;return true;}; if(!in()){np--;continue;}
  for(int it=0;it<400;it++){steps++; if(nat(b.data())||!in()){ok=false;break;} double wm=0;int j=0;double jw=0;F{double w=wid(b[i],i);wm=max(wm,w);if(w>jw){jw=w;j=i;}} double q[N]; if(wm<.35&&wm>1e-7&&lin(b.data(),q)){ok=false;break;} if(wm<1e-6){small++;break;} double m=mid(b[j],j); if(v[j]<m)b[j].u=m;else b[j].l=m;}
  if(!ok){bad++;if(bad<4){printf("LOST point:");for(int i=0;i<16;i++)printf(" %.6g",v[i]);puts("");F printf(" %s[%.6g,%.6g]",NM[i],b[i].l,b[i].u);puts("");}} } end: printf("CONTROL signs %g %g: points %ld, followed to width 1e-6: %ld, lost: %ld, steps %ld, largest residual of the 11 shifted equations at the points %.2g\n",SA,SB,np,small,bad,steps,fm); return bad>0;}
int main(int ac,char**av){ if(!strcmp(av[1],"follow"))return follow(ac,av); double tl=atof(av[1]),mw=atof(av[2]); B x(N);F{x[i]={atof(av[3+2*i]),atof(av[4+2*i])};} SA=atof(av[25]);SB=atof(av[26]); if(ac>31)for(int i=0;i<5;i++){double s=atof(av[27+i]);dl[i]={dn(dn(s)),up(up(s))};} clock_t c0=clock();
 auto step=[&](B&b,int&j)->int{ if(nat(b.data()))return 1; double inf[N],wm=0; F {inf[i]=wid(b[i],i);wm=max(wm,inf[i]);} if(wm<.35){double q[N];if(lin(b.data(),q))return 2; F inf[i]=(b[i].u>b[i].l)*(.3*inf[i]/wm+q[i]);} j=0;F if(inf[i]>inf[j])j=i; if(wm<mw)return 3; return 0;};
 vector<B>st{x};long n=0,by[4]={0}; while(st.size()){B b=st.back();st.pop_back();n++;int j;int r=step(b,j);by[r]++;if(r)continue;double m=mid(b[j],j);B c=b;b[j].u=m;c[j].l=m;st.push_back(b);st.push_back(c);if((n&255)==0&&double(clock()-c0)/CLOCKS_PER_SEC>tl)break;}
 printf("boxes %ld unresolved %ld open %zu time %.1f s -> %s\n",n,by[3],st.size(),double(clock()-c0)/CLOCKS_PER_SEC,(st.empty()&&!by[3])?"EMPTY":"NOT DECIDED"); }
