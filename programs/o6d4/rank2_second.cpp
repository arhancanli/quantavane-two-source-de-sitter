// Rank two, program 2: forward-backward propagation on the equations of the text file rank2.eq, a mean-value test, and bisection.  No formula of the problem is in this file.
// Every result is moved outward by more than one rounding error.
// usage: rank2_second rank2.eq sk sg seconds minwidth  name=lo,hi ...  [point=18 numbers]      search; with a point, constants are added to all equations so that the point solves them (controls)
//        rank2_second rank2.eq sk sg follow file      control: each line has 18 numbers k g p m n e R S t y o x1 x2 x3 v L T W; the box that contains the point must survive
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <fstream>
#include <iostream>
#include <ctime>
#include <algorithm>
using namespace std; const double INF=1e200;
static inline double op(char c,double a,double b,int rnd){ double r=c=='+'?a+b:c=='-'?a-b:c=='*'?a*b:c=='/'?a/b:sqrt(a); double w=fabs(r)*2.3e-16+1e-300; return rnd==2?r-w:r+w;}
#define LO 2
#define HI 3
struct I{double l,u;}; static inline double cl(double x){return x<-INF?-INF:x>INF?INF:x;} static inline I mk(double l,double u){return {l<=-INF?-INF:cl(l),u>=INF?INF:cl(u)};}
static inline double bl(char c,double a,double b,int r){ if(c=='+'||c=='-'){double bb=c=='-'?-b:b; if(fabs(a)>=INF||fabs(b)>=INF){ if(r==LO)return (a<=-INF||bb<=-INF)?-INF:INF; return (a>=INF||bb>=INF)?INF:-INF;} return op(c,a,b,r);} if(c=='*'){ if(a==0||b==0)return 0; if(fabs(a)>=INF||fabs(b)>=INF)return ((a>0)==(b>0))?INF:-INF; return op('*',a,b,r);} return 0;}
static inline I add(I a,I b){return mk(bl('+',a.l,b.l,LO),bl('+',a.u,b.u,HI));} static inline I sub(I a,I b){return mk(bl('-',a.l,b.u,LO),bl('-',a.u,b.l,HI));}
static inline I mul(I a,I b){ if(a.l>=0&&b.l>=0)return mk(bl('*',a.l,b.l,LO),bl('*',a.u,b.u,HI)); double l=INF,u=-INF; for(double x:{a.l,a.u})for(double z:{b.l,b.u}){l=min(l,bl('*',x,z,LO));u=max(u,bl('*',x,z,HI));} return mk(l,u);}
static inline I sqr(I a){ double m=max(fabs(a.l),fabs(a.u)),q=(a.l<=0&&a.u>=0)?0:min(fabs(a.l),fabs(a.u)); return mk(q==0?0:bl('*',q,q,LO),bl('*',m,m,HI));}
static inline double dv(double a,double b,int r){ if(a==0)return 0; if(fabs(a)>=INF)return ((a>0)==(b>0))?INF:-INF; if(fabs(b)>=INF)return 0; return op('/',a,b,r);}
static inline I quo(I r,I b){ // hull of {x: x*b=r}
 if(b.l>0||b.u<0){double l=INF,u=-INF;for(double x:{r.l,r.u})for(double z:{b.l,b.u}){l=min(l,dv(x,z,LO));u=max(u,dv(x,z,HI));}return mk(l,u);}
 if(r.l<=0&&r.u>=0)return {-INF,INF}; if(b.l==0&&b.u==0)return {1,-1}; if(b.l==0)return r.l>0?mk(dv(r.l,b.u,LO),INF):mk(-INF,dv(r.u,b.u,HI)); if(b.u==0)return r.l>0?mk(-INF,dv(r.l,b.l,HI)):mk(dv(r.u,b.l,LO),INF); return {-INF,INF};}
static inline I cap(I a,I b){return {max(a.l,b.l),min(a.u,b.u)};} static inline bool em(I a){return !(a.l<=a.u);} static inline double sr(double x,int r){return x<=0?0:x>=INF?INF:max(0.0,op('q',x,0,r));}
struct Nd{char t;int a,b;double c;}; struct Eq{string name;vector<Nd>n;}; vector<string>V; map<string,int>id; vector<Eq>E; int SK=1,SG=1;
struct P{const string&s;size_t i;vector<Nd>&n; void sp(){while(i<s.size()&&s[i]==' ')i++;} int nd(char t,int a,int b,double c=0){n.push_back({t,a,b,c});return n.size()-1;}
 int ex(){int a=te();for(;;){sp();if(i<s.size()&&(s[i]=='+'||s[i]=='-')){char c=s[i++];int b=te();a=nd(c,a,b);}else return a;}}
 int te(){int a=fa();for(;;){sp();if(i<s.size()&&s[i]=='*'){i++;int b=fa();a=nd('*',a,b);}else return a;}}
 int fa(){int a=at();sp();if(i<s.size()&&s[i]=='^'){i+=2;a=nd('2',a,0);}return a;}
 int at(){sp();if(s[i]=='('){i++;int a=ex();sp();i++;return a;} if(isdigit(s[i])){size_t j;double v=stod(s.substr(i),&j);i+=j;return nd('c',0,0,v);} size_t j=i;while(j<s.size()&&isalnum(s[j]))j++;string w=s.substr(i,j-i);i=j;if(w=="sk")return nd('c',0,0,SK);if(w=="sg")return nd('c',0,0,SG);if(!id.count(w)){id[w]=V.size();V.push_back(w);}return nd('v',id[w],0);} };
vector<double>shift_; double*PT=0;
static bool revise(int q,I*x){ static vector<I>r;auto&n=E[q].n;r.resize(n.size()); for(size_t i=0;i<n.size();i++){auto&d=n[i];switch(d.t){case'c':r[i]={d.c,d.c};break;case'v':r[i]=x[d.a];break;case'+':r[i]=add(r[d.a],r[d.b]);break;case'-':r[i]=sub(r[d.a],r[d.b]);break;case'*':r[i]=mul(r[d.a],r[d.b]);break;default:r[i]=sqr(r[d.a]);}}
 double s=shift_.empty()?0:shift_[q],w=shift_.empty()?0:1e-12*(1+fabs(s)); size_t z=n.size()-1; r[z]=cap(r[z],{s-w,s+w}); if(em(r[z]))return false;
 for(size_t i=z+1;i-->0;){auto&d=n[i];I v=r[i];if(em(v))return false; switch(d.t){case'v':x[d.a]=cap(x[d.a],v);if(em(x[d.a]))return false;break;case'+':r[d.a]=cap(r[d.a],sub(v,r[d.b]));r[d.b]=cap(r[d.b],sub(v,r[d.a]));break;case'-':r[d.a]=cap(r[d.a],add(v,r[d.b]));r[d.b]=cap(r[d.b],sub(r[d.a],v));break;case'*':r[d.a]=cap(r[d.a],quo(v,r[d.b]));r[d.b]=cap(r[d.b],quo(v,r[d.a]));break;case'2':{I a=r[d.a];double m=sr(v.u,HI),l=sr(v.l,LO);a=cap(a,{-m,m});if(l>0){if(a.l>-l)a.l=max(a.l,l);if(a.u<l)a.u=min(a.u,-l);}r[d.a]=a;break;}default:break;} if(d.t!='v'&&d.t!='c'){if(em(r[d.a])||(d.t!='2'&&em(r[d.b])))return false;}}
 return true;}
static bool contract(I*x,int sw){ size_t nv=V.size(); for(int s=0;s<sw;s++){double a=0,b=0;for(size_t i=0;i<nv;i++)a+=min(1.0,(x[i].u-x[i].l)/(1e-9+max(fabs(x[i].l),fabs(x[i].u)))); for(size_t q=0;q<E.size();q++)if(!revise(q,x))return false; for(size_t i=0;i<nv;i++)b+=min(1.0,(x[i].u-x[i].l)/(1e-9+max(fabs(x[i].l),fabs(x[i].u)))); if(b>.93*a)break;} return true;}
// preconditioned mean-value test: some fixed combination sum l_q f_q has no zero in the box (interval gradients by reverse differentiation)
static bool lintest(const I*x,vector<double>*infl){ size_t nv=V.size(),ne=E.size(); static vector<I>r,ad,g,fm; static vector<double>c,rd,J,sc,M,fv; g.assign(ne*nv,I{0,0});fm.resize(ne);c.resize(nv);rd.resize(nv);J.resize(ne*nv);sc.assign(ne,1e-300);fv.resize(ne);
 for(size_t i=0;i<nv;i++){ if(fabs(x[i].l)>=INF||fabs(x[i].u)>=INF)return false; c[i]=.5*(x[i].l+x[i].u); rd[i]=max(op('-',x[i].u,c[i],HI),op('-',c[i],x[i].l,HI)); }
 for(size_t q=0;q<ne;q++){auto&n=E[q].n;r.resize(n.size()); for(int pass=0;pass<2;pass++){ for(size_t i=0;i<n.size();i++){auto&d=n[i];switch(d.t){case'c':r[i]={d.c,d.c};break;case'v':r[i]=pass?x[d.a]:I{c[d.a],c[d.a]};break;case'+':r[i]=add(r[d.a],r[d.b]);break;case'-':r[i]=sub(r[d.a],r[d.b]);break;case'*':r[i]=mul(r[d.a],r[d.b]);break;default:r[i]=sqr(r[d.a]);}} if(!pass){fm[q]=r.back(); if(!shift_.empty())fm[q]=add(fm[q],{-shift_[q]-1e-12*(1+fabs(shift_[q])),-shift_[q]+1e-12*(1+fabs(shift_[q]))});} }
  ad.assign(n.size(),I{0,0});ad.back()={1,1}; for(size_t i=n.size();i-->0;){auto&d=n[i];I a=ad[i];switch(d.t){case'v':g[q*nv+d.a]=add(g[q*nv+d.a],a);break;case'+':ad[d.a]=a;ad[d.b]=a;break;case'-':ad[d.a]=a;ad[d.b]={-a.u,-a.l};break;case'*':ad[d.a]=mul(a,r[d.b]);ad[d.b]=mul(a,r[d.a]);break;case'2':ad[d.a]=mul({2,2},mul(a,r[d.a]));break;default:break;}}
  for(size_t i=0;i<nv;i++){I&z=g[q*nv+i];J[q*nv+i]=.5*(z.l+z.u);sc[q]+=max(fabs(z.l),fabs(z.u))*rd[i];} fv[q]=.5*(fm[q].l+fm[q].u); }
 if(infl){infl->assign(nv,0);for(size_t i=0;i<nv;i++)for(size_t q=0;q<ne;q++)(*infl)[i]+=max(fabs(g[q*nv+i].l),fabs(g[q*nv+i].u))*rd[i]/sc[q];}
 for(double reg:{1e-3,3e-2}){ size_t w=ne+1;M.assign(ne*w,0); for(size_t a=0;a<ne;a++){for(size_t b=0;b<=a;b++){double s=0;for(size_t i=0;i<nv;i++)s+=J[a*nv+i]*J[b*nv+i]*rd[i]*rd[i];s/=sc[a]*sc[b];M[a*w+b]=M[b*w+a]=s;}M[a*w+a]+=reg;M[a*w+ne]=fv[a]/sc[a];}
  for(size_t i=0;i<ne;i++)for(size_t j=i+1;j<ne;j++){double f=M[j*w+i]/M[i*w+i];if(f!=0)for(size_t l=i;l<=ne;l++)M[j*w+l]-=f*M[i*w+l];} vector<double>l(ne);for(size_t i=ne;i-->0;){double s=M[i*w+ne];for(size_t j=i+1;j<ne;j++)s-=M[i*w+j]*l[j];l[i]=s/M[i*w+i];} for(size_t a=0;a<ne;a++)l[a]/=sc[a];
  I s={0,0};for(size_t a=0;a<ne;a++)s=add(s,mul({l[a],l[a]},fm[a]));double wd=0;for(size_t i=0;i<nv;i++){if(rd[i]==0)continue;I z={0,0};for(size_t a=0;a<ne;a++)z=add(z,mul({l[a],l[a]},g[a*nv+i]));wd=op('+',wd,op('*',max(fabs(z.l),fabs(z.u)),rd[i],HI),HI);} if(s.l>wd||s.u<-wd)return true;}
 return false;}
const char*SPL[]={"k","g","p","m","n","e","R","S","t","y","o"}; double SC[]={1,1,2,2,2,0,4,4,3,.7,.5};
int main(int ac,char**av){ SK=atoi(av[2]);SG=atoi(av[3]); ifstream f(av[1]);string ln;while(getline(f,ln)){if(ln.empty()||ln[0]=='#')continue;size_t j=ln.find(' ');Eq q;q.name=ln.substr(0,j);string s=ln.substr(j);P p{s,0,q.n};p.ex();E.push_back(q);}
 size_t nv=V.size(); vector<I>x(nv,I{-INF,INF}); auto pos=[&](const char*w,double u){x[id[w]]={0,u};}; for(auto w:{"k","g","p","m","n","L","T","y","o","W"})pos(w,1e4); int sp[11];for(int i=0;i<11;i++)sp[i]=id[SPL[i]];
 auto pick=[&](I*b,double&wm){int j=0;wm=-1;for(int i=0;i<11;i++){I v=b[sp[i]];double d=v.u-v.l,w=i==5?d/max(v.u,1e-300):d/max(SC[i],(i<2||i>8?0:.5)*max(fabs(v.l),fabs(v.u)));if(w>wm){wm=w;j=i;}}return j;};
 auto mid=[&](I v,int i){ if(i==5&&v.l>0&&v.u>1.5*v.l)return sqrt(v.l*v.u); double s=1,l=v.l,u=v.u; if(u<=0){s=-1;swap(l,u);l=-l;u=-u;} if(l>=0&&u>4*max(l,1.0))return s*(l<.5?(u>16?.5*sqrt(u):.5*u):sqrt(l*u)); return .5*(v.l+v.u);};
 const char*nm[]={"k","g","p","m","n","e","R","S","t","y","o","x1","x2","x3","v","L","T","W"}; vector<double>v(18); double big=0;
 auto shift=[&]{ vector<double>val(nv);for(int i=0;i<18;i++)val[id[nm[i]]]=v[i]; shift_.assign(E.size(),0); for(size_t q=0;q<E.size();q++){auto&n=E[q].n;vector<double>r(n.size());for(size_t i=0;i<n.size();i++){auto&d=n[i];r[i]=d.t=='c'?d.c:d.t=='v'?val[d.a]:d.t=='+'?r[d.a]+r[d.b]:d.t=='-'?r[d.a]-r[d.b]:d.t=='*'?r[d.a]*r[d.b]:r[d.a]*r[d.a];}shift_[q]=r.back(); static const char*ex="B X1 X2 X3 W U TR R S BI TD H4 WK TO ";if(strstr(ex,(E[q].name+" ").c_str()))big=max(big,fabs(r.back()));} return val; };
 if(!strcmp(av[4],"follow")){ ifstream g(av[5]); long np=0,lost=0,small=0; for(;;){bool ok=true;for(auto&z:v)if(!(g>>z))ok=false;if(!ok)break;np++; vector<double>val=shift();
   vector<I>b=x;for(auto w:{"R","S"})b[id[w]]={-1e4,1e4};b[id["t"]]={1,100};b[id["e"]]={1e-9,1};bool good=true;for(int it=0;it<500;it++){ if(!contract(b.data(),4)){good=false;break;} for(size_t i=0;i<nv;i++)if(val[i]<b[i].l-1e-9*(1+fabs(val[i]))||val[i]>b[i].u+1e-9*(1+fabs(val[i])))good=false; if(!good)break; double wm;int j=pick(b.data(),wm);if(wm<.3&&wm>1e-6&&lintest(b.data(),0)){good=false;break;}if(wm<1e-5){small++;break;}I&z=b[sp[j]];double m=mid(z,j);if(val[sp[j]]<m)z.u=m;else z.l=m;} if(!good){lost++;if(lost<4){printf("LOST");for(double z:v)printf(" %.5g",z);puts("");}}}
  printf("CONTROL signs %d %d: points %ld followed to width 1e-5: %ld, lost %ld; largest residual of the 14 equations that hold at the points %.2g\n",SK,SG,np,small,lost,big);return 0;}
 double tl=atof(av[4]),mw=atof(av[5]); for(int i=6;i<ac;i++){string s=av[i];size_t j=s.find('='),c=s.find(','); if(s.substr(0,j)=="point"){char*q=av[i]+6;for(auto&z:v){z=strtod(q,&q);q++;}shift();continue;}x[id[s.substr(0,j)]]={atof(s.substr(j+1,c-j-1).c_str()),atof(s.substr(c+1).c_str())};}
 clock_t c0=clock();vector<vector<I>>st{x};long n=0,stuck=0,nl=0;size_t dep=0;vector<double>inf;while(st.size()){vector<I>b=st.back();st.pop_back();n++;if(contract(b.data(),4)){double wm;int j=pick(b.data(),wm);if(wm<mw){stuck++;continue;} if(wm<.3){ if(lintest(b.data(),&inf)){nl++;continue;} if(inf.size()==nv){double bw=-1;for(int i=0;i<11;i++){I v=b[sp[i]];double d=v.u-v.l,w=i==5?d/max(v.u,1e-300):d/max(SC[i],(i<2||i>8?0:.5)*max(fabs(v.l),fabs(v.u)));double u=d>0?.3*w/wm+.3*inf[sp[i]]:-1;if(u>bw){bw=u;j=i;}}} } I z=b[sp[j]];double m=mid(z,j);auto c=b;b[sp[j]].u=m;c[sp[j]].l=m;st.push_back(b);st.push_back(c);dep=max(dep,st.size());}if((n&63)==0&&double(clock()-c0)/CLOCKS_PER_SEC>tl)break;}
 printf("boxes %ld unresolved %ld open %zu time %.1f s -> %s\n",n,stuck,st.size(),double(clock()-c0)/CLOCKS_PER_SEC,st.empty()&&!stuck?"EMPTY":"NOT DECIDED"); }
