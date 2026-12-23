// Program 1.  Branch and bound with interval constraint propagation for polynomial equations sum_j c_j m_j = 0.
// ROUNDING.  The processor stays in round-to-nearest.  After EVERY operation + * / sqrt the computed lower end is replaced by the next smaller double (dn), the computed upper
// end by the next larger one (up).  Round-to-nearest is off by less than one step, also for denormal results, results that underflow to 0 and results that overflow:
// dn(0) = -4.9e-324, dn(+inf) = DBL_MAX, up(-inf) = -DBL_MAX.  Only results that are exact by themselves are not moved: 0*x = 0, 0+x = x, negation.
// Subtraction is x + (-y).  Roots: a guess is corrected until its power, computed with outward rounding, is on the right side.  Constants in the files are small integers (exact).
// Infinite end points mean "no bound"; the variables themselves are finite numbers.  NaN never decides anything: it is counted and the count is printed.
// Compile: clang++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math -o first first.cpp        (-DFLAWED: a multiplication that does not round outward at underflow, for a control only)
// Use: first constraints region seconds | first -test < operations | first -point constraints region points
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <cfloat>
#include <vector>
#include <string>
#include <algorithm>
#include <map>
#include <chrono>
using namespace std;
#ifdef __FAST_MATH__
#error "no fast-math"
#endif
static const double INF=INFINITY; static long nancount=0;
struct I{double l,h;};
static inline double step(double x,int s){ int64_t u; memcpy(&u,&x,8); u+=s; memcpy(&x,&u,8); return x; }          // neighbour in absolute value: s=+1 away from 0, s=-1 towards 0
static inline double dn(double x){ if(x==-INF)return x; if(x==0)return -4.9406564584124654e-324; return step(x,x>0?-1:1); }
static inline double up(double x){ return -dn(-x); }
static inline double al(double a,double b){ if(a==0)return b; if(b==0)return a; double r=a+b; if(r!=r){nancount++;return -INF;} return dn(r); }
static inline double ah(double a,double b){ if(a==0)return b; if(b==0)return a; double r=a+b; if(r!=r){nancount++;return INF;} return up(r); }
static inline I add(I a,I b){ return {al(a.l,b.l),ah(a.h,b.h)}; }
static inline I sub(I a,I b){ return add(a,{-b.h,-b.l}); }
#ifndef FLAWED
static inline double ml(double a,double b){ return (a==0||b==0)?0:dn(a*b); }
static inline double mh(double a,double b){ return (a==0||b==0)?0:up(a*b); }
static inline I mul(I a,I b){ return { min(min(ml(a.l,b.l),ml(a.l,b.h)),min(ml(a.h,b.l),ml(a.h,b.h))), max(max(mh(a.l,b.l),mh(a.l,b.h)),max(mh(a.h,b.l),mh(a.h,b.h))) }; }
#else
static inline double odn(double x){return isinf(x)?x:x-fabs(x)*4.5e-16-1e-300;} static inline double oup(double x){return isinf(x)?x:x+fabs(x)*4.5e-16+1e-300;} static inline double mz(double a,double b){return (a==0||b==0)?0:a*b;}
static inline I mul(I a,I b){ double p=mz(a.l,b.l),q=mz(a.l,b.h),r=mz(a.h,b.l),s=mz(a.h,b.h); double l=min(min(p,q),min(r,s)),h=max(max(p,q),max(r,s)); return {l==0?0:odn(l),h==0?0:oup(h)}; }
#endif
static I powi(I a,int e){                                                              // e >= 1
  if(e==1) return a;
  if(e%2==0){ double x=fabs(a.l),y=fabs(a.h),lo=(a.l<=0&&a.h>=0)?0:min(x,y),hi=max(x,y); I b={lo,hi},r=b; for(int i=1;i<e;i++) r=mul(r,b); if(r.l<0) r.l=0; return r; }
  I L={a.l,a.l},H={a.h,a.h},x=L,y=H; for(int i=1;i<e;i++){ x=mul(x,L); y=mul(y,H); } return {x.l,y.h}; }
static inline bool isbad(I a){ return a.l!=a.l||a.h!=a.h; }
static const I NONE={1,0};
// o contains every finite x with x*d in r for some d in D.  false: no information.
static bool dv(I r,I d,I&o){
  if(d.l>0||d.h<0){ I v={dn(1/d.h),up(1/d.l)}; if(d.l>0){ if(v.l<0) v.l=0; } else if(v.h>0) v.h=0; o=mul(r,v); return true; }
  if(r.l<=0&&r.h>=0) return false;
  if(d.l==0&&d.h==0){ o=NONE; return true; }
  if(d.l==0){ if(r.l>0){ double q=dn(r.l/d.h); o={q>0?q:0,INF}; } else { double q=up(r.h/d.h); o={-INF,q<0?q:0}; } }
  else if(d.h==0){ if(r.l>0){ double q=up(r.l/d.l); o={-INF,q<0?q:0}; } else { double q=dn(r.h/d.l); o={q>0?q:0,INF}; } }
  else return false;
  if(isbad(o)){ nancount++; return false; } return true; }
static double ipow(double y,int e,bool upper){ I r=powi({y,y},e); return upper?r.h:r.l; }
static double rootu(double x,int e){ if(x<=0) return 0; if(x==INF) return INF; double y=(e==2)?sqrt(x):pow(x,1.0/e); for(double f=2.3e-16;;f*=2){ y=up(y); if(ipow(y,e,false)>=x) return y; y=up(y*(1+f)); } }   // y^e >= x certified
static double rootd(double x,int e){ if(x<=0) return 0; if(x==INF) x=DBL_MAX; double y=(e==2)?sqrt(x):pow(x,1.0/e); for(double f=2.3e-16;;f*=2){ y=dn(y); if(y<=0) return 0; if(ipow(y,e,true)<=x) return y; y=dn(y*(1-f)); } } // y^e <= x certified
static double sru(double x,int e){ return x>=0?rootu(x,e):-rootd(-x,e); } static double srd(double x,int e){ return x>=0?rootd(x,e):-rootu(-x,e); }

struct Mon{ double c; int k; int v[8],e[8]; }; struct Con{ string nm; vector<Mon> m; vector<int> vs; };
static int nv,nc; static vector<string> VN; static map<string,int> id; static vector<Con> C; typedef vector<I> Box; static long nrev=0;
static bool meet(I&x,I y,bool&ch){                                                     // x := x cap y ; false if empty
  if(isbad(y)){ nancount++; return true; }
  double l=max(x.l,y.l),h=min(x.h,y.h); if(l>h) return false; double w=x.h-x.l;
  if(isinf(w)?((isinf(x.l)&&!isinf(l))||(isinf(x.h)&&!isinf(h))):(h-l<w*0.98)) ch=true; x={l,h}; return true; }
static bool revise(Con&c,Box&b,vector<char>&chg){ int M=c.m.size(); static I t[64],P[65],S[65]; nrev++;
  for(int j=0;j<M;j++){ I r={c.m[j].c,c.m[j].c}; for(int i=0;i<c.m[j].k;i++) r=mul(r,powi(b[c.m[j].v[i]],c.m[j].e[i])); if(isbad(r)){ nancount++; r={-INF,INF}; } t[j]=r; }
  P[0]={0,0}; for(int j=0;j<M;j++) P[j+1]=add(P[j],t[j]); S[M]={0,0}; for(int j=M-1;j>=0;j--) S[j]=add(S[j+1],t[j]);
  if(P[M].l>0||P[M].h<0) return false;
  for(int j=0;j<M;j++){ Mon&m=c.m[j]; if(m.k==0) continue; I o=add(P[j],S[j+1]),R={-o.h,-o.l}; if(R.l>t[j].h||R.h<t[j].l) return false; if(R.l<=t[j].l&&R.h>=t[j].h) continue; R.l=max(R.l,t[j].l); R.h=min(R.h,t[j].h);
    for(int i=0;i<m.k;i++){ I q={m.c,m.c},v; for(int l=0;l<m.k;l++) if(l!=i) q=mul(q,powi(b[m.v[l]],m.e[l])); if(isbad(q)){ nancount++; continue; } if(!dv(R,q,v)) continue; if(isbad(v)){ nancount++; continue; } if(v.l>v.h) return false;
      I&x=b[m.v[i]]; int e=m.e[i]; bool ch=false;
      if(e==1){ if(!meet(x,v,ch)) return false; }
      else if(e%2==0){ if(v.h<0) return false; double hi=rootu(v.h,e),lo=v.l>0?rootd(v.l,e):0; if(!meet(x,{-hi,hi},ch)) return false; if(lo>0){ if(x.l>-lo){ if(!meet(x,{lo,INF},ch)) return false; } else if(x.h<lo){ if(!meet(x,{-INF,-lo},ch)) return false; } } }
      else if(!meet(x,{srd(v.l,e),sru(v.h,e)},ch)) return false;
      if(ch) chg[m.v[i]]=1; } }
  return true; }
static bool prop(Box&b,int maxr){ vector<char> chg(nv,1); for(int r=0;r<maxr;r++){ vector<char> cur=chg; fill(chg.begin(),chg.end(),0); bool any=false;
    for(auto&c:C){ bool need=false; for(int v:c.vs) if(cur[v]||chg[v]){ need=true; break; } if(!need) continue; any=true; if(!revise(c,b,chg)) return false; }
    if(!any) break; bool z=false; for(char q:chg) z|=q; if(!z) break; } return true; }
static vector<pair<int,double>> sel;
static int choose(const Box&b,double&bw,double&c){ int bv=-1; bw=0; for(auto&p:sel){ I x=b[p.first]; double w; if(isinf(x.l)||isinf(x.h)) w=3*p.second; else w=(x.h-x.l)*p.second/(1+p.second*min(fabs(x.l),fabs(x.h))); if(w>bw){ bw=w; bv=p.first; } } if(bv<0) return -1;
  I x=b[bv]; if(isinf(x.h)&&isinf(x.l)) c=0; else if(isinf(x.h)) c=max(2*fabs(x.l),4.0); else if(isinf(x.l)) c=-max(2*fabs(x.h),4.0); else c=0.5*(x.l+x.h); if(!(c>x.l&&c<x.h)) return -1; return bv; }
static void readcons(const char*fn){ FILE*f=fopen(fn,"r"); char s[64]; if(!f||fscanf(f,"%d %d",&nv,&nc)!=2) exit(1); for(int i=0;i<nv;i++){ if(fscanf(f,"%63s",s)!=1) exit(1); VN.push_back(s); id[s]=i; }
  for(int i=0;i<nc;i++){ Con c; int M; if(fscanf(f,"%63s %d",s,&M)!=2||M>63) exit(1); c.nm=s; vector<char> u(nv,0); for(int j=0;j<M;j++){ Mon m; int cc; if(fscanf(f,"%d %d",&cc,&m.k)!=2||m.k>8) exit(1); m.c=cc; for(int l=0;l<m.k;l++){ if(fscanf(f,"%d %d",&m.v[l],&m.e[l])!=2) exit(1); u[m.v[l]]=1; } c.m.push_back(m); } for(int v=0;v<nv;v++) if(u[v]) c.vs.push_back(v); C.push_back(c); } fclose(f); }
static void readregion(const char*fn,Box&b0){ FILE*f=fopen(fn,"r"); char s[64]; double lo,hi,wt; if(!f) exit(1); while(fscanf(f,"%63s %lf %lf %lf",s,&lo,&hi,&wt)==4){ int v=id.at(s); b0[v]={lo,hi}; if(wt>0) sel.push_back({v,wt}); } if(!feof(f)) exit(1); fclose(f); }
static int selftest(){ char op[16]; double a,b,c,d; int e; while(scanf("%15s %lf %lf %lf %lf %d",op,&a,&b,&c,&d,&e)==6){ I x={a,b},y={c,d},o=NONE; string s=op; bool inf=true;
    if(s=="add") o=add(x,y); else if(s=="sub") o=sub(x,y); else if(s=="mul") o=mul(x,y); else if(s=="pow") o=powi(x,e); else if(s=="div") inf=dv(x,y,o); else if(s=="root") o={0.0,rootu(b,e)}; else if(s=="rootlow") o={a>0?rootd(a,e):0,INF}; else if(s=="step") o={dn(a),up(a)};
    if(!inf) puts("noinfo"); else printf("%a %a\n",o.l,o.h); } printf("nan %ld\n",nancount); return 0; }
// Follows, from the start box, only the boxes that contain a given point.  With constraints relaxed so that the point is admissible no such box may be discarded or cut.
static int points(const char*reg,const char*pf){ Box b0(nv,I{-INF,INF}); readregion(reg,b0); FILE*f=fopen(pf,"r"); char s[64]; int np=0,cut=0; long steps=0; while(fscanf(f," POINT %63s",s)==1){ string nm=s; Box b=b0; vector<double> p(nv,NAN); double lo,hi,v; for(int i=0;i<nv;i++){ if(fscanf(f,"%63s %lf %lf %lf",s,&lo,&hi,&v)!=4) return 1; int j=id.at(s); b[j]={lo,hi}; p[j]=v; }
    np++; bool ok=true; int d=0; for(;d<3000&&ok;d++){ steps++; if(!prop(b,30)){ ok=false; if(cut<3) printf("  point %s: box DISCARDED at depth %d\n",nm.c_str(),d); break; } for(int j=0;j<nv&&ok;j++) if(p[j]==p[j]&&!(b[j].l<=p[j]&&p[j]<=b[j].h)){ ok=false; if(cut<3) printf("  point %s: %s=%.17g CUT from [%.17g,%.17g] at depth %d\n",nm.c_str(),VN[j].c_str(),p[j],b[j].l,b[j].h,d); }
      double bw,c; int bv=choose(b,bw,c); if(bv<0||bw<0.003) break; if(p[bv]<=c) b[bv].h=c; else b[bv].l=c; } if(!ok) cut++; }
  printf("POINTS %d, boxes on their paths %ld, points lost %d, nan %ld -> %s\n",np,steps,cut,nancount,cut?"LOST":"ALL KEPT"); return 0; }
int main(int ac,char**av){ if(ac>1&&!strcmp(av[1],"-test")) return selftest(); if(ac>4&&!strcmp(av[1],"-point")){ readcons(av[2]); return points(av[3],av[4]); } if(ac<4) return 1;
  readcons(av[1]); Box b0(nv,I{-INF,INF}); readregion(av[2],b0); double tl=atof(av[3]); vector<Box> st{b0}; vector<int> dp{0}; long nb=0,left=0; int mxd=0; double done=0; auto t0=chrono::steady_clock::now();
  while(!st.empty()){ if(nb%4096==4095&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl) break; Box b=st.back(); st.pop_back(); int D=dp.back(); dp.pop_back(); mxd=max(mxd,D); nb++;
    if(!prop(b,30)){ done+=ldexp(1.0,-D); continue; } double bw,c; int bv=choose(b,bw,c); if(bv<0||bw<0.003){ left++; done+=ldexp(1.0,-D); continue; }
    Box d=b; b[bv].h=c; d[bv].l=c; st.push_back(d); st.push_back(b); dp.push_back(D+1); dp.push_back(D+1); }
  printf("RESULT program 1 %s %s constraints %d boxes %ld unresolved %ld open %zu finished-part %.6f maxdepth %d nan %ld time %.1f s -> %s\n",av[1],av[2],nc,nb,left,st.size(),done,mxd,nancount,chrono::duration<double>(chrono::steady_clock::now()-t0).count(),(left==0&&st.empty())?"EMPTY":"NOT FINISHED"); return 0; }
