// Program 2.  Own interval arithmetic with DIRECTED ROUNDING: fesetround(FE_UPWARD) for the whole run, an interval [l,h] is stored
// as (m,h) = (-l,h), so every bound is an upper bound and every operation + * / sqrt rounds upwards.  Upward rounding is an upper bound also at underflow (a positive product that is too small gives
// 4.9e-324, a negative one gives -0) and at overflow (a negative product that is too large gives -DBL_MAX).  Roots of order > 2 are certified by multiplying back; NaN is counted and decides nothing.
// Own propagation (full sweeps in reverse order), own bisection rule.  The program reads 91 (86) of the 99 (94) constraints and DERIVES the other 8 itself: derive() builds each new
// polynomial, multiplies it by a positive unit and checks in integer arithmetic that the result is a polynomial combination of constraints of the file.
// Compile: clang++ -O2 -std=c++17 -frounding-math -ffp-model=strict -ffp-contract=off -o second second.cpp
// Use: second constraints region seconds | second -dump constraints | second -test < operations | second -point constraints region points (constraints as in the file, nothing derived)
#include <cfenv>
#include <cmath>
#include <cfloat>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <map>
#include <ctime>
#pragma STDC FENV_ACCESS ON
#ifdef __FAST_MATH__
#error "no fast-math"
#endif
typedef double D; struct J{D m,h;}; static const D oo=HUGE_VAL; static long nanc=0;
static inline D mx(D a,D b){return a>b?a:b;} static inline D mn(D a,D b){return a<b?a:b;}
static inline D pr(D a,D b){ if(a==0||b==0) return 0; volatile D r=a*b; return r; }
static inline J plus(J a,J b){ volatile D x=a.m+b.m,y=a.h+b.h; if(x!=x||y!=y){ nanc++; return {oo,oo}; } return {x,y}; }
static inline J neg(J a){return {a.h,a.m};}
static inline J times(J a,J b){ D l=-a.m,k=-b.m; return { mx(mx(pr(a.m,k),pr(a.m,b.h)),mx(pr(-a.h,k),pr(-a.h,b.h))), mx(mx(pr(l,k),pr(l,b.h)),mx(pr(a.h,k),pr(a.h,b.h))) }; }
static inline J sq(J a){ D u=mx(a.m,a.h); D lo=(a.m>=0&&a.h>=0)?0:mn(fabs(a.m),fabs(a.h)); return {pr(-lo,lo),pr(u,u)}; }
static J pw(J a,int e){ if(e==1)return a; if(e==2)return sq(a); if(e%2==0)return sq(pw(a,e/2)); D l=-a.m; if(l>=0||a.h<=0) return times(a,pw(a,e-1)); return times(a,pw(a,e-1)); }
static inline bool isn(J a){return a.m!=a.m||a.h!=a.h;}
static inline bool empty(J a){return -a.m>a.h;}
static J inv(J d){ volatile D u=1.0/(-d.m),v=-1.0/d.h; return {v,u}; }                 // d of one sign: [1/h , 1/l]
static bool quot(J r,J d,J&o){ D dl=-d.m,rl=-r.m;                                       // o contains all finite x with x*d in r ; false: no information
  if(dl>0||d.h<0){ J i=inv(d); if(dl>0&&i.m>0)i.m=0; if(d.h<0&&i.h>0)i.h=0; o=times(r,i); return true; }
  if(rl<=0&&r.h>=0) return false; if(dl==0&&d.h==0){ o={-1,-2}; return true; }
  if(dl==0){ if(rl>0){ volatile D v=(-rl)/d.h; o={v,oo}; } else { volatile D v=r.h/d.h; o={oo,v}; } }
  else if(d.h==0){ if(rl>0){ volatile D v=rl/dl; o={oo,v}; } else { D a=-dl; volatile D v=r.h/a; o={v,oo}; } }   // r.h<0, dl<0: x >= r.h/dl, so -x <= r.h/(-dl)
  else return false; if(isn(o)){ nanc++; return false; } return true; }
static D pup(D y,int e){ D r=y; for(int i=1;i<e;i++) r=pr(r,y); return r; } static D pdo(D y,int e){ D r=y; for(int i=1;i<e;i++) r=-pr(-r,y); return r; }  // bounds of y^e, y >= 0
static D rup(D x,int e){ if(x<=0)return 0; if(x==oo)return oo; if(e==2){ volatile D r=sqrt(x); return r; } D y=pow(x,1.0/e); for(D f=4e-16;pdo(y,e)<x;f*=2) y=nextafter(y*(1+f),oo); return y; }
static D rdn(D x,int e){ if(x<=0)return 0; if(x==oo)x=DBL_MAX; D y=e==2?sqrt(x):pow(x,1.0/e); for(D f=4e-16;pup(y,e)>x;f*=2){ y=nextafter(y,0.0); if(pup(y,e)<=x) break; y=nextafter(y-y*f,0.0); if(y<=0) return 0; } return y; }

struct T_{int c; std::vector<std::pair<int,int>> f;}; struct Q{std::string nm; std::vector<T_> t;}; static int nv; static std::vector<std::string> nmv; static std::map<std::string,int> id; static std::vector<Q> qs; typedef std::vector<J> X;
// ---- integer polynomials, only for derive()
typedef std::map<std::vector<int>,long long> Pl;
static Pl K(long long c){ Pl p; if(c) p[std::vector<int>(nv,0)]=c; return p; }
static Pl V(const char*s){ Pl p; std::vector<int> e(nv,0); e[id.at(s)]=1; p[e]=1; return p; }
static Pl operator+(const Pl&a,const Pl&b){ Pl r=a; for(auto&t:b){ if(!(r[t.first]+=t.second)) r.erase(t.first); } return r; }
static Pl operator*(const Pl&a,const Pl&b){ Pl r; for(auto&s:a)for(auto&t:b){ std::vector<int> e(nv); for(int i=0;i<nv;i++)e[i]=s.first[i]+t.first[i]; if(!(r[e]+=s.second*t.second)) r.erase(e); } return r; }
static Pl operator-(const Pl&a,const Pl&b){ return a+K(-1)*b; } static Pl operator*(long long c,const Pl&a){ return K(c)*a; }
static Pl F(const char*nm){ for(auto&q:qs) if(q.nm==nm){ Pl p; for(auto&t:q.t){ std::vector<int> e(nv,0); for(auto&f:t.f)e[f.first]+=f.second; if(!(p[e]+=t.c)) p.erase(e); } return p; } fprintf(stderr,"no constraint %s\n",nm); exit(1); }
static void put(const char*nm,const Pl&p){ Q q; q.nm=nm; for(auto&t:p){ T_ u; u.c=(int)t.second; for(int i=0;i<nv;i++) if(t.first[i]) u.f.push_back({i,t.first[i]}); q.t.push_back(u);} qs.push_back(q); }
static void must(const char*nm,const Pl&unit,const Pl&p,const Pl&comb){ if(!(unit*p-comb).empty()){ printf("derivation of %s FAILED\n",nm); exit(1); } put(nm,p); }
static void derive(){ for(const char*s:{"e8","aP","bP"}){ id[s]=nv++; nmv.push_back(s); }
  Pl T=V("T"),one=K(1),rho=id.count("rho")?V("rho"):one,lam=V("lam"),el=rho*rho*lam,s=V("s"),a2=V("a2"),b2=V("b2"),I3=V("I3"),I2=V("I2"),t1=V("t1"),ay=V("ay"),Th=V("Th1")+V("Th2"),Z=V("Z"),n=V("n"),e8=V("e8"),aP=V("aP"),bP=V("bP"),qq=V("qq");
  Pl cE=e8+T-K(8),cA=aP-a2*I3,cB=bP-b2*I3; put("e8",cE); put("aP",cA); put("bP",cB);                                            // definitions of the three new variables
  // qZ: (T rho lam q1)^2 = Z^2 (8-T)^2 by constraint q1, and n lam q1^2 = qq
  Pl u=T*rho*lam*V("q1"),v=Z*(K(8)-T); must("qZ",one,n*Z*Z*e8*e8-el*T*T*qq, n*Z*Z*cE*(e8+K(8)-T)-n*F("q1")*(u+v)-rho*rho*lam*T*T*F("qq"));
  // I2b: eliminate Pis, Pd, Pp between I, I2, Pis, Pd, Pd6, w2, bw, s.   G = el((1+s)I3+bw-I2)-rho Pp , H = el(I2-bw)-s rho Pp
  Pl S1=one+s,Gg=S1*F("Pd")+F("Pis")-el*S1*F("Pd6")-el*F("I2")-el*F("w2")-el*V("w2")*F("s")+el*F("bw"),Hh=rho*(rho*lam*F("I2")-F("I"));
  must("I2b",el*S1,I2-aP-bP-V("bw"), Hh-s*Gg-el*S1*(cA+cB)+el*S1*I3*F("s"));
  must("exb",one,V("ex")-K(12)+V("Th1")+2*(t1*ay)-V("Th2")-6*a2-a2*T-a2*Th-aP, F("ex")+a2*F("Pd6")-cA);                          // insert Pd = 6+T+Th+I3
  must("ayu",el,2*(ay*ay*V("u"))+ay*ay*V("ez")-V("Th2")*V("Vy")*V("d"), Z*Z*V("d")*F("ay")-ay*ay*F("Zs")-V("Vy")*V("d")*F("Th2"));  // eliminate Z^2
  must("Q3d",one,V("Q3")-K(4)+V("Th2")-2*(t1*ay)+V("Vy")*V("d")+6*a2+a2*T+a2*Th+aP, F("Q3b")-a2*F("Pd6")+cA); }
// ---- propagation
static bool cut(J&x,J y,bool&c){ if(isn(y)){ nanc++; return true; } D m=mn(x.m,y.m),h=mn(x.h,y.h); if(-m>h)return false; if((x.m==oo&&m<oo)||(x.h==oo&&h<oo)||((m+h)<0.97*(x.m+x.h)))c=true; x={m,h}; return true; }
static bool one(const Q&q,X&b,bool&c){ int M=q.t.size(); J v[64]; for(int j=0;j<M;j++){ J r={-(D)q.t[j].c,(D)q.t[j].c}; for(auto&f:q.t[j].f) r=times(pw(b[f.first],f.second),r); if(isn(r)){ nanc++; r={oo,oo}; } v[j]=r; }
  for(int j=M-1;j>=0;j--){ J rest={0,0}; for(int i=0;i<M;i++) if(i!=j) rest=plus(rest,v[i]); J R=neg(rest); if(-R.m>v[j].h||R.h<-v[j].m) return false; const T_&t=q.t[j]; J RR={mn(R.m,v[j].m),mn(R.h,v[j].h)}; if(t.f.empty()) continue;
    for(size_t i=0;i<t.f.size();i++){ J o={-(D)t.c,(D)t.c}; for(size_t l=0;l<t.f.size();l++) if(l!=i) o=times(o,pw(b[t.f[l].first],t.f[l].second)); J w; if(isn(o)){ nanc++; continue; } if(!quot(RR,o,w)) continue; if(isn(w)){ nanc++; continue; } if(empty(w)) return false; J&x=b[t.f[i].first]; int e=t.f[i].second;
      if(e==1){ if(!cut(x,w,c)) return false; }
      else if(e%2==0){ if(w.h<0) return false; D h=rup(w.h,e),l=rdn(-w.m,e); if(!cut(x,{h,h},c)) return false; if(l>0){ if(-x.m>-l){ if(!cut(x,{-l,oo},c)) return false; } else if(x.h<l){ if(!cut(x,{oo,-l},c)) return false; } } }
      else { D h=w.h>=0?rup(w.h,e):-rdn(-w.h,e), m=w.m>=0?rup(w.m,e):-rdn(-w.m,e); if(!cut(x,{m,h},c)) return false; } } }
  return true; }
static bool sweep(X&b){ for(int r=0;r<12;r++){ bool c=false; for(int i=(int)qs.size()-1;i>=0;i--) if(!one(qs[i],b,c)) return false; if(!c) break; } return true; }
static std::vector<std::pair<int,D>> wg;
static int choose(const X&b,D&bw,D&c){ int bv=-1; bw=0; for(auto&p:wg){ J x=b[p.first]; D q; if(x.m==oo||x.h==oo) q=2.5*p.second; else q=(x.m+x.h)*p.second/(0.7+p.second*mx(0,mx(-x.m,-x.h))); if(q>bw){bw=q;bv=p.first;} } if(bv<0) return -1;
  J x=b[bv]; if(x.m==oo&&x.h==oo)c=0; else if(x.h==oo)c=mx(3*fabs(x.m),3.0); else if(x.m==oo)c=-mx(3*fabs(x.h),3.0); else c=-x.m+0.48*(x.h+x.m); return (c>-x.m&&c<x.h)?bv:-1; }
static void readcons(const char*fn){ FILE*f=fopen(fn,"r"); int nc; char s[64]; if(!f||fscanf(f,"%d %d",&nv,&nc)!=2)exit(1); for(int i=0;i<nv;i++){ if(fscanf(f,"%63s",s)!=1)exit(1); id[s]=i; nmv.push_back(s);} for(int i=0;i<nc;i++){ Q q; int M; if(fscanf(f,"%63s %d",s,&M)!=2||M>63)exit(1); q.nm=s; for(int j=0;j<M;j++){ T_ t; int k; if(fscanf(f,"%d %d",&t.c,&k)!=2)exit(1); while(k--){int a,b; if(fscanf(f,"%d %d",&a,&b)!=2)exit(1); t.f.push_back({a,b});} q.t.push_back(t);} qs.push_back(q);} fclose(f); }
static void readregion(const char*fn,X&b0){ FILE*f=fopen(fn,"r"); if(!f)exit(1); char s[64]; D lo,hi,wt; while(fscanf(f,"%63s %lf %lf %lf",s,&lo,&hi,&wt)==4){ int v=id.at(s); b0[v]={-lo,hi}; if(wt>0)wg.push_back({v,wt}); } if(!feof(f))exit(1); fclose(f); }
static int selftest(){ char op[16]; D a,b,c,d; int e; while(scanf("%15s %lf %lf %lf %lf %d",op,&a,&b,&c,&d,&e)==6){ J x={-a,b},y={-c,d},o={0,0}; std::string s=op; bool inf=true;
    if(s=="add") o=plus(x,y); else if(s=="sub") o=plus(x,neg(y)); else if(s=="mul") o=times(x,y); else if(s=="pow") o=pw(x,e); else if(s=="div") inf=quot(x,y,o); else if(s=="root") o={0,rup(b,e)}; else if(s=="rootlow") o={-rdn(a,e),oo}; else { inf=false; }
    if(!inf) puts("noinfo"); else printf("%a %a\n",-o.m,o.h); } printf("nan %ld\n",nanc); return 0; }
static int points(const char*reg,const char*pf){ X b0(nv,J{oo,oo}); readregion(reg,b0); FILE*f=fopen(pf,"r"); char s[64]; int np=0,lost=0; long steps=0; while(fscanf(f," POINT %63s",s)==1){ std::string nm=s; X b=b0; std::vector<D> p(nv,NAN); D lo,hi,v; for(int i=0;i<nv;i++){ if(fscanf(f,"%63s %lf %lf %lf",s,&lo,&hi,&v)!=4) return 1; int j=id.at(s); b[j]={-lo,hi}; p[j]=v; }
    np++; bool ok=true; for(int d=0;d<3000&&ok;d++){ steps++; if(!sweep(b)){ ok=false; if(lost<3) printf("  point %s: box DISCARDED at depth %d\n",nm.c_str(),d); break; } for(int j=0;j<nv&&ok;j++) if(p[j]==p[j]&&!(-b[j].m<=p[j]&&p[j]<=b[j].h)){ ok=false; if(lost<3) printf("  point %s: %s=%.17g CUT from [%.17g,%.17g] at depth %d\n",nm.c_str(),nmv[j].c_str(),p[j],-b[j].m,b[j].h,d); }
      D bw,c; int bv=choose(b,bw,c); if(bv<0||bw<0.002) break; if(p[bv]<=c) b[bv].h=c; else b[bv].m=-c; } if(!ok) lost++; }
  printf("POINTS %d, boxes on their paths %ld, points lost %d, nan %ld -> %s\n",np,steps,lost,nanc,lost?"LOST":"ALL KEPT"); return 0; }
int main(int ac,char**av){ fesetround(FE_UPWARD); { volatile D a=1.0,e=ldexp(1.0,-60),t=5e-324; volatile D s=a+e,r=-a-e,q=t*0.25; if(!(s>1.0&&r==-1.0&&q>0)){ puts("rounding mode not active"); return 1; } }
  if(ac>1&&!strcmp(av[1],"-test")) return selftest(); if(ac>4&&!strcmp(av[1],"-point")){ readcons(av[2]); return points(av[3],av[4]); }
  if(ac>2&&!strcmp(av[1],"-dump")){ readcons(av[2]); derive(); printf("%d %zu\n",nv,qs.size()); for(auto&s:nmv)printf("%s ",s.c_str()); puts(""); for(auto&q:qs){ printf("%s %zu\n",q.nm.c_str(),q.t.size()); for(auto&t:q.t){ printf("%d %zu",t.c,t.f.size()); for(auto&f:t.f)printf(" %d %d",f.first,f.second); puts(""); } } return 0; }
  if(ac<4) return 1; readcons(av[1]); size_t old=qs.size(); if(!id.count("e8")) derive(); X b0(nv,J{oo,oo}); readregion(av[2],b0); D tl=atof(av[3]);
  std::vector<X> st{b0}; std::vector<int> dp{0}; long n=0,sm=0; int md=0; D done=0; clock_t t0=clock();
  while(!st.empty()){ if(n%2048==2047&&(clock()-t0)/(D)CLOCKS_PER_SEC>tl)break; X b=st.back(); int d=dp.back(); st.pop_back(); dp.pop_back(); n++; if(d>md)md=d; if(!sweep(b)){done+=ldexp(1.0,-d);continue;}
    D bw,c; int bv=choose(b,bw,c); if(bv<0||bw<0.002){ sm++; done+=ldexp(1.0,-d); continue; } X e=b; b[bv].h=c; e[bv].m=-c; st.push_back(b); st.push_back(e); dp.push_back(d+1); dp.push_back(d+1); }
  printf("RESULT program 2 %s %s constraints %zu+%zu boxes %ld unresolved %ld open %zu finished-part %.6f maxdepth %d nan %ld time %.1f s -> %s\n",av[1],av[2],old,qs.size()-old,n,sm,st.size(),done,md,nanc,(clock()-t0)/(D)CLOCKS_PER_SEC,(st.empty()&&sm==0)?"EMPTY":"NOT FINISHED"); return 0; }
