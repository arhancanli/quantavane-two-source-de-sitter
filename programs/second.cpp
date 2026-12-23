// Second certificate (independent of first.cpp): h(a1..a4,A,B) > 0 on a compact set. C++17 with the ball arithmetic library Arb (part of FLINT 3).
//   h = sum over n in {-1,0,1}^4 of c(n) exp(-m_n),  c(n) = product over n_i != 0 of (-1/2),  m_n = sum_ij n_i n_j a_i a_j rho_ij,
//   rho_ii = 1, rho_12 = rho_34 = -cos A, rho_13 = rho_24 = -cos B, rho_14 = rho_23 = cos(A+B).
//   Set: a1 >= a2 >= a3 >= a4 >= 0, a3 <= 4, a2 <= a3+a4+4.5, a1 <= a2+a3+a4+8, A, B >= 0, A+B <= pi.
// Method. On a box with centre c and half widths r let S be the set of the last n indices, n = 0, ..., 4 (three charges: 0, ..., 3). We bound
// f = h / prod_{i in S} a_i^2 from below. Every n is allowed on every box; the choice only decides how good the bound is. First the n of the box above is tried
// (at the start: the number of c_i < THR), then the others; one positive bound is enough. If there is none, the box is cut in the direction that is worst for
// the n with the largest ratio (lower bound)/(value at the centre).
//  (1) Value, gradient and second derivatives of f at the point c: from the plain sum above, in Arb, with enough digits for the cancellation.
//  (2) Taylor terms of order >= 3: coefficient majorants. Along x(t) = c + t d, |d_i| <= r_i, every function is a power series in t; if |q_k| <= Q_k for
//      all k then products and exponentials are bounded in the same way. For i in S the division by a_i^2 is done with
//         g(0) - (g(a)+g(-a))/2 = -(a^2/2) int_{-1}^{1} (1-|s|) g''(s a) ds,   int (1-|s|) ds = 1,
//      so that only derivatives of Gaussians occur (recursion T_{k+e_i} = 2 eta_i T_k - 2 sum_j k_j rho_ij T_{k-e_j}).
//  (3) Terms with a positive coefficient may be replaced by a tangent, exp(-m) >= exp(-m0)(1+m0-m); any term may be replaced by a constant lower bound.
// Majorants are computed in IEEE double precision with sums and products of numbers >= 0 and are enlarged by 1e-9 at the end; signed quantities in double
// precision (type V) carry a bound for their rounding error. All exponentials, sines and cosines in accepted boxes come from Arb. A first pass in plain double precision only chooses n, the options and the splitting direction.
// Build: g++ -O2 -std=c++17 second.cpp -lflint -o second     Use: ./second MODE PART PARTS SECONDS     MODE: main, three, lemma, control, self,
// size (estimate; PART = start box, PART = -1: all), print (boxes with their bounds for check_points.py). PARTS = number of start boxes (11305 in mode main) makes
// every start box a part of its own.
// Every call prints one line that starts with LINE and has exit code 0 only if its status is CERTIFIED (control: only if it is FAILED, as it must).
#include <flint/arb.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <chrono>
using std::vector; using std::max; using std::min;
static slong PREC=64;
// ---------------------------------------------------------------- numbers: R = Arb ball, or double for the guide
struct R{arb_t x;R(){arb_init(x);}R(double d){arb_init(x);arb_set_d(x,d);}R(const R&o){arb_init(x);arb_set(x,o.x);}R(R&&o)noexcept{arb_init(x);arb_swap(x,o.x);}
  R&operator=(const R&o){arb_set(x,o.x);return*this;}R&operator=(R&&o)noexcept{arb_swap(x,o.x);return*this;}~R(){arb_clear(x);}};
static inline R operator+(const R&a,const R&b){R r;arb_add(r.x,a.x,b.x,PREC);return r;} static inline R operator-(const R&a,const R&b){R r;arb_sub(r.x,a.x,b.x,PREC);return r;}
static inline R operator*(const R&a,const R&b){R r;arb_mul(r.x,a.x,b.x,PREC);return r;} static inline R operator-(const R&a){R r;arb_neg(r.x,a.x);return r;}
static inline void am(R&r,const R&a,const R&b){arb_addmul(r.x,a.x,b.x,PREC);} static inline void am(double&r,double a,double b){r+=a*b;}
static inline R ex(const R&a){R r;arb_exp(r.x,a.x,PREC);return r;} static inline double ex(double a){return exp(a);}
static inline R inv(const R&a){R r;arb_inv(r.x,a.x,PREC);return r;} static inline double inv(double a){return 1/a;}
static inline void sc(const R&a,R&s,R&c){arb_sin_cos(s.x,c.x,a.x,PREC);} static inline void sc(double a,double&s,double&c){s=sin(a);c=cos(a);}
static arf_t TMP; // scratch
static inline double ub(const R&a){arb_get_abs_ubound_arf(TMP,a.x,53);return arf_get_d(TMP,ARF_RND_CEIL);} static inline double ub(double a){return fabs(a);}       // >= |a|
static inline double lo(const R&a){arb_get_lbound_arf(TMP,a.x,53);return arf_get_d(TMP,ARF_RND_FLOOR);} static inline double lo(double a){return a;}                 // <= a
static inline double hi(const R&a){arb_get_ubound_arf(TMP,a.x,53);return arf_get_d(TMP,ARF_RND_CEIL);} static inline double hi(double a){return a;}                  // >= a
static inline double expu(double x,const R*){R r(x);slong p=PREC;PREC=53;r=ex(r);PREC=p;return hi(r);} static inline double expu(double x,const double*){return exp(x);} // >= e^x
// ---------------------------------------------------------------- majorants: bounds of the coefficients of 1, t, t^2 and of the sum of all higher ones
struct Q{double c,d,e,r;double tot()const{return c+d+e+r;}};
static inline Q operator+(const Q&a,const Q&b){return{a.c+b.c,a.d+b.d,a.e+b.e,a.r+b.r};} static inline Q operator*(double k,const Q&a){return{k*a.c,k*a.d,k*a.e,k*a.r};}
static inline Q operator*(const Q&a,const Q&b){return{a.c*b.c,a.c*b.d+a.d*b.c,a.c*b.e+a.d*b.d+a.e*b.c,a.r*b.tot()+(a.c+a.d+a.e)*b.r+a.d*b.e+a.e*(b.d+b.e)};}
// ---------------------------------------------------------------- index tables
static int IX[6][6];
struct Raw{int n[4];double c;}; struct Grp{int n[4];int nz;double C;vector<Raw> raw;}; static vector<Grp> GR[2][16];
static void tables(){int k=0;for(int i=0;i<6;i++)for(int j=i;j<6;j++)IX[i][j]=IX[j][i]=k++;
  for(int d=0;d<2;d++)for(int S=0;S<16;S++){vector<Grp>&V=GR[d][S];for(int x=0;x<81;x++){Raw w;int y=x,f=0,z=0;w.c=1;for(int i=0;i<4;i++){w.n[i]=y%3;y/=3;if(w.n[i]==2)w.n[i]=-1;if(w.n[i]){w.c*=-.5;if(!f)f=w.n[i];}}
      if(d&&w.n[0])continue;if(f<0)continue;if(f)w.c*=2;int m[4],g=0;for(int i=0;i<4;i++){m[i]=(S>>i&1)?0:w.n[i];if(m[i]){z++;if(!g)g=m[i];}}for(int i=0;i<4;i++)m[i]*=(g<0?-1:1);
      Grp*p=0;for(Grp&u:V)if(!memcmp(u.n,m,sizeof m))p=&u;if(!p){Grp u;memcpy(u.n,m,sizeof m);u.nz=z;u.C=z?ldexp(z&1?-2.:2.,-z):1;V.push_back(u);p=&V.back();}p->raw.push_back(w);}}}
struct Box{double l[6],h[6];int n=-1;}; // n: number of small charges used on the box above, -1 = none
static double THR=0.6,FAC=1; static int DROP=0;
template<class T> struct Jet{T v,g[6],h[21];};
template<class T> struct Pt{T a[4],s[4],c[4],rho[4];}; // s, c: sine and cosine for the pairings 1 (A), 2 (B), 3 (A+B); rho by pairing i^j
template<class T> static void mjet(const Pt<T>&p,const int*n,Jet<T>&J){ // m_n with first and second derivatives
  T na[4];for(int i=0;i<4;i++)na[i]=n[i]?(n[i]>0?p.a[i]:-p.a[i]):T(0.);T X[4];for(int k=1;k<4;k++){int j=k==1?2:1;X[k]=na[0]*na[k]+na[j]*na[j^k];}
  J.v=T(0.);for(int i=0;i<4;i++)if(n[i])am(J.v,na[i],na[i]);T w(0.);for(int k=1;k<4;k++)am(w,X[k],p.rho[k]);J.v=J.v+w+w;
  T xs=X[3]*p.s[3],xc=X[3]*p.c[3];for(auto&z:J.h)z=T(0.);
  for(int i=0;i<4;i++){J.g[i]=T(0.);if(!n[i])continue;T u=na[i];for(int k=1;k<4;k++)if(n[i^k])am(u,na[i^k],p.rho[k]);T t(2.*n[i]);J.g[i]=u*t;
    for(int j=i;j<4;j++)if(n[j])J.h[IX[i][j]]=i==j?T(2.):p.rho[i^j]*T(2.*n[i]*n[j]);T z=na[i^3]*p.s[3];J.h[IX[i][4]]=(na[i^1]*p.s[1]-z)*t;J.h[IX[i][5]]=(na[i^2]*p.s[2]-z)*t;}
  T two(2.);J.g[4]=(X[1]*p.s[1]-xs)*two;J.g[5]=(X[2]*p.s[2]-xs)*two;J.h[IX[4][4]]=(X[1]*p.c[1]-xc)*two;J.h[IX[5][5]]=(X[2]*p.c[2]-xc)*two;J.h[IX[4][5]]=-(xc*two);}
// largest value of -(g.d + d.H.d/2) for |d_i| <= r_i: exact in each variable, absolute values for the mixed terms
template<class T> static double loss(const T*g,const T*H,const double*r,double*w){double z=0;for(int i=0;i<6;i++){double G=ub(g[i]),k=lo(H[IX[i][i]]),q=k>0&&G<k*r[i]?G*G/(2*k):G*r[i]-.5*k*r[i]*r[i];q=max(q,0.);double u=0;
    for(int j=0;j<6;j++)if(j!=i)u+=.5*ub(H[IX[i][j]])*r[i]*r[j];z+=q+u;if(w)w[i]=G*r[i]+u+.5*fabs(k)*r[i]*r[i];}return z;}
static double exptail(double E,double u1,double u2,double ur){double z=E-1-u1-.5*u1*u1-u2;(void)ur;return max(z,0.)+1e-14*E;} // E >= exp(u1+u2+ur); 1e-14 E covers the rounding of this line
// ---------------------------------------------------------------- division by a_i^2, i in S: average over s in [-1,1]^S, done over cells of s with the largest value in each cell
struct V{double m,e;V(double a=0,double b=0):m(a),e(b){}double up()const{return fabs(m)+e;}}; // centre and radius in double; every operation adds its own rounding error
static inline V operator+(V a,V b){double m=a.m+b.m;return V(m,(a.e+b.e)*(1+1e-15)+3e-16*fabs(m));} static inline V operator-(V a){return V(-a.m,a.e);} static inline V operator-(V a,V b){return a+(-b);}
static inline V operator*(V a,V b){double m=a.m*b.m;return V(m,(fabs(a.m)*b.e+a.e*fabs(b.m)+a.e*b.e)*(1+1e-15)+3e-16*fabs(m)+1e-300);}
static V toV(double x){return V(x,1e-15*(1+fabs(x)));} static V toV(const R&x){double m=hi(x);return V(m,ub(x-R(m)));}
static int JJ[5]={0,6,6,4,2};
template<class T> static Q cells(const Pt<T>&,const Pt<V>&p,const Q*ro,const Q*aq,const double*c,const double*r,const Grp&G,int S,int ns,const int*si,const T*tag){
  int J=JJ[ns],tot=1,p3[5]={1,3,9,27,81};for(int i=0;i<ns;i++)tot*=J;Q res{0,0,0,0};
  for(int q=0;q<tot;q++){V N[4];double wt=ldexp(1.,-ns),hw=1./J,Nu[4];for(int i=0;i<4;i++)N[i]=V(G.n[i]);int y=q;bool skip=false;
    for(int x=0;x<ns;x++){int z=y%J;y/=J;double l=-1+2.*z/J,h=-1+2.*(z+1)/J,m=.5*(l+h);if(!G.nz&&x==0){if(m<0){skip=true;break;}wt*=2;}wt*=(h-l)*(1-fabs(m));N[si[x]]=V(m,hw*(1+1e-12));} // J even: 1-|s| is linear in every cell
    if(skip)continue;for(int i=0;i<4;i++)Nu[i]=N[i].up();
    V na[4],X[4],eta[4],dA[4],dB[4];for(int i=0;i<4;i++)na[i]=N[i]*p.a[i];for(int k=1;k<4;k++){int j=k==1?2:1;X[k]=na[0]*na[k]+na[j]*na[j^k];}
    double u1=0,u2=0,ur=0,mid=0,ms=0,down=0;
    for(int i=0;i<4;i++){V t(0.);double mm=0;for(int k=0;k<4;k++){t=t+na[i^k]*p.rho[k];mm+=N[i^k].m*c[i^k]*p.rho[k].m;}eta[i]=t;V z=na[i^3]*p.s[3];dA[i]=na[i^1]*p.s[1]-z;dB[i]=na[i^2]*p.s[2]-z;
      mid+=N[i].m*c[i]*mm;ms+=fabs(N[i].m)*c[i];if(S>>i&1){down+=2*N[i].e*c[i]*fabs(mm);if(ns==4)down+=.5*(FAC==1?1:4)*N[i].e*N[i].e*c[i]*c[i];}
      u1+=2*Nu[i]*eta[i].up()*r[i];for(int j=0;j<4;j++)u2+=Nu[i]*Nu[j]*ro[i^j].c*r[i]*r[j];u2+=2*Nu[i]*r[i]*(dA[i].up()*r[4]+dB[i].up()*r[5]);}
    V xs=X[3]*p.s[3],xc=X[3]*p.c[3];u1+=2*((X[1]*p.s[1]-xs).up()*r[4]+(X[2]*p.s[2]-xs).up()*r[5]);u2+=(X[1]*p.c[1]-xc).up()*r[4]*r[4]+(X[2]*p.c[2]-xc).up()*r[5]*r[5]+2*xc.up()*r[4]*r[5];
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(Nu[i]>0&&Nu[j]>0)ur+=2*Nu[i]*Nu[j]*(aq[i]*aq[j]*ro[i^j]).r;
    double low=mid-down*(1+1e-12)-1e-12*(1+ms*ms);if(FAC==1&&G.nz+ns<=3)low=max(low,0.); // smallest exponent in the cell: |v+x|^2 >= |v|^2-2|v.x| for plane vectors; smallest eigenvalue of rho >= -1/2 if ns = 4
    double Ee=expu(-low,tag),Ev=expu((u1+u2+ur)*(1+1e-12),tag);Q ee={Ee,Ee*u1,Ee*(.5*u1*u1+u2),Ee*exptail(Ev,u1,u2,ur)};
    Q et[4];for(int x=0;x<ns;x++){int i=si[x];Q t{0,0,0,0};for(int k=0;k<4;k++)t=t+Nu[i^k]*(aq[i^k]*ro[k]);double d=dA[i].up()*r[4]+dB[i].up()*r[5];for(int k=0;k<4;k++)d+=Nu[i^k]*r[i^k]*ro[k].c;et[x]={eta[i].up()+1e-12,d,t.e,t.r};}
    Q t[81];double t0[81],t1[81];t[0]={1,0,0,0};t0[0]=t1[0]=1; // t: majorants; t0: values at the centre of the cell; t1: majorants of t0
    for(int z=1;z<p3[ns];z++){int i=ns-1;while(z/p3[i]%3==0)i--;int w=z-p3[i];Q f=2.*(et[i]*t[w]);double em=0;for(int k=0;k<4;k++)em+=N[si[i]^k].m*c[si[i]^k]*p.rho[k].m;double f0=2*em*t0[w],f1=2*fabs(em)*t1[w];
      for(int j=0;j<ns;j++){int k=w/p3[j]%3;if(!k)continue;int o=si[i]^si[j];Q rr=ro[o];rr.c+=1e-12;f=f+(2.*k)*(rr*t[w-p3[j]]);f0-=2*k*p.rho[o].m*t0[w-p3[j]];f1+=2*k*fabs(p.rho[o].m)*t1[w-p3[j]];}t[z]=f;t0[z]=f0;t1[z]=f1;}
    Q tt=t[p3[ns]-1];tt.c=min(tt.c,fabs(t0[p3[ns]-1])+max(0.,tt.c-t1[p3[ns]-1])+1e-11*tt.c);res=res+wt*(tt*ee);}
  return res;}
struct Opt{int k;}; // 0 Taylor, 1 constant, 2 tangent
struct Out{double lb,val,w[6];};
static long evals=0;
template<class T> static Out eval(const Box&b,int small,Opt*op,bool guide){ // small = n = size of S
  Out o;double c[6],r[6];for(int i=0;i<6;i++){c[i]=.5*(b.l[i]+b.h[i]);r[i]=max(b.h[i]-c[i],c[i]-b.l[i])*(1+1e-15);o.w[i]=0;}if(DROP){c[0]=0;r[0]=0;}
  int S=0,ns=0,si[4];double lost=0,big=0;evals++;for(int i=max(DROP,4-small);i<4;i++){S|=1<<i;si[ns++]=i;double q=max(0.,-log2(c[i]));lost+=2*q;big=max(big,q);}
  if(!guide)PREC=ns?(slong)(90+lost+2*big):64;
  Pt<T> p;for(int i=0;i<4;i++)p.a[i]=T(c[i]);T Aa(c[4]),Bb(c[5]);sc(Aa,p.s[1],p.c[1]);sc(Bb,p.s[2],p.c[2]);sc(Aa+Bb,p.s[3],p.c[3]);
  if(FAC!=1)for(int k=1;k<4;k++){p.s[k]=p.s[k]*T(FAC);p.c[k]=p.c[k]*T(FAC);}p.rho[0]=T(1.);p.rho[1]=-p.c[1];p.rho[2]=-p.c[2];p.rho[3]=p.c[3];
  Q ro[4],aq[4];ro[0]={1,0,0,0};double ra[4]={0,r[4],r[5],r[4]+r[5]};for(int k=1;k<4;k++){double x=ra[k],S1=ub(p.s[k]),C1=ub(p.c[k]);ro[k]={C1,S1*x,.5*C1*x*x,FAC*x*x*x/6/(1-x/4)};}for(int i=0;i<4;i++)aq[i]={c[i],r[i],0,0};
  Pt<V> pv;for(int i=0;i<4;i++){pv.a[i]=V(c[i]);pv.rho[i]=toV(p.rho[i]);if(i){pv.s[i]=toV(p.s[i]);pv.c[i]=toV(p.c[i]);}}
  Jet<T> q; // product of a_i^-2 over S
  if(ns){T iv[4];q.v=T(1.);for(int k=0;k<ns;k++){iv[si[k]]=inv(p.a[si[k]]);q.v=q.v*iv[si[k]]*iv[si[k]];}for(int x=0;x<ns;x++){int i=si[x];q.g[i]=q.v*iv[i]*T(-2.);for(int y=x;y<ns;y++){int j=si[y];q.h[IX[i][j]]=q.v*iv[i]*iv[j]*T(i==j?6.:4.);}}}
  vector<Grp>&V=GR[DROP][S];Jet<T> sum;sum.v=T(0.);for(auto&z:sum.g)z=T(0.);for(auto&z:sum.h)z=T(0.);T full(0.);double K=0,TL=0;const T*tag=0;
  for(size_t gi=0;gi<V.size();gi++){Grp&G=V[gi];Jet<T> m;mjet(p,G.n,m);T e0=ex(-m.v);double E0=ub(e0),aC=fabs(G.C);
    // majorant of the exponent (without the variables of S)
    double u1=0,u2=0,ur=0,sh[6];for(int i=0;i<6;i++){double g=ub(m.g[i])*r[i],s=0;for(int j=0;j<6;j++)s+=.5*ub(m.h[IX[i][j]])*r[i]*r[j];u1+=g;u2+=s;sh[i]=g+s;}
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(G.n[i]&&G.n[j])ur+=2*(aq[i]*aq[j]*ro[i^j]).r;
    double Eu=expu((u1+u2+ur)*(1+1e-12),tag),tail,cst;bool euc=G.nz<=3&&FAC==1;
    double sup=E0*Eu;if(euc)sup=min(sup,1.); // charges with at most three terms: m >= 0
    if(!ns){tail=E0*exptail(Eu,u1,u2,ur);cst=G.C<0?-sup:max(0.,1-(hi(m.v)+(u1+u2+ur)*(1+1e-9)));}
    else{Q g=cells(p,pv,ro,aq,c,r,G,S,ns,si,tag);tail=g.r;cst=-g.tot();for(int x=0;x<ns;x++){int i=si[x];double z=0;for(int k=1;k<4;k++)if(G.n[i^k]||(S>>(i^k)&1))z+=(c[i^k]+r[i^k])*ub(p.rho[k]);sh[i]+=2*r[i]*(z+c[i]+r[i]); // sh: weights for the choice of the splitting direction only
        for(int k=1;k<4;k++){int j=i^k;bool in=S>>j&1;if(!in&&!G.n[j])continue;double y=ub(p.s[k])*(2*c[i]*c[j]+(in?1:2*c[j]));if(k!=2)sh[4]+=y*r[4];if(k!=1)sh[5]+=y*r[5];if(!in)sh[j]+=2*r[j]*ro[k].c;}}
      if(!G.nz&&ns<=3&&FAC==1)cst=max(cst,0.); // plane vectors: Gaussian average of a product of terms (1-cos)/a^2 >= 0
      if(ns==1&&FAC==1&&G.C<0)cst=max(cst,-sup);} // exp(-m)(1-exp(-a^2)cosh(..))/a^2 <= exp(-m)
    double shs=0;for(double z:sh)shs+=z;
    int k=op[gi].k;Jet<T> J;double lv=0,lossT=0,lossC=0;
    if(guide||k!=1){ // Taylor data of the group at the centre
      J.v=T(0.);for(auto&z:J.g)z=T(0.);for(auto&z:J.h)z=T(0.);
      for(const Raw&w:G.raw){Jet<T> M;const Jet<T>*Z=&m;T E;if(ns&&memcmp(w.n,G.n,sizeof w.n)){mjet(p,w.n,M);Z=&M;E=ex(-M.v)*T(w.c);}else E=e0*T(w.c);J.v=J.v+E;T y[6];for(int i=0;i<6;i++){y[i]=-(E*Z->g[i]);J.g[i]=J.g[i]+y[i];}
        if(k==2&&!guide){for(int i=0;i<21;i++)J.h[i]=J.h[i]-E*Z->h[i];}else for(int i=0;i<6;i++)for(int j=i;j<6;j++){T&h=J.h[IX[i][j]];h=h-y[i]*Z->g[j]-E*Z->h[IX[i][j]];}}
      if(ns){Jet<T> F;F.v=J.v*q.v;for(int i=0;i<6;i++)F.g[i]=J.g[i]*q.v;for(int x=0;x<ns;x++)am(F.g[si[x]],J.v,q.g[si[x]]);for(int i=0;i<21;i++)F.h[i]=J.h[i]*q.v;
        for(int x=0;x<ns;x++){int i=si[x];for(int j=0;j<6;j++){T z=J.g[j]*q.g[i];T&h=F.h[IX[i][j]];h=h+z;if(i==j)h=h+z;}for(int y=x;y<ns;y++){int j=si[y];am(F.h[IX[i][j]],J.v,q.h[IX[i][j]]);}}J=F;}
      lv=lo(J.v);}
    if(guide){full=full+J.v;lossT=loss(J.g,J.h,r,(double*)0)+aC*tail;lossC=lv-aC*cst;k=lossC<lossT?1:0;
      if(!ns&&G.C>0&&G.nz){T H[21];double E=ub(J.v);for(int i=0;i<21;i++)H[i]=T(-E)*m.h[i];double l2=loss(J.g,H,r,(double*)0)+aC*E0*ur;if(l2<lossT&&l2<=lossC){k=2;for(int i=0;i<21;i++)J.h[i]=H[i];}}
      op[gi].k=k;}
    double part;if(k==1){K+=aC*cst*(cst<0?1+1e-9:1-1e-9);part=lossC;}else{double t=k==2?aC*E0*ur:aC*tail;TL+=t;part=t;sum.v=sum.v+J.v;for(int i=0;i<6;i++)sum.g[i]=sum.g[i]+J.g[i];for(int i=0;i<21;i++)sum.h[i]=sum.h[i]+J.h[i];}
    if(guide&&shs>0&&std::isfinite(part))for(int i=0;i<6;i++)o.w[i]+=part*sh[i]/shs;}
  double w2[6],L=loss(sum.g,sum.h,r,w2),v=lo(sum.v);for(int i=0;i<6;i++)o.w[i]+=w2[i];
  o.lb=v+K-(L+TL)*(1+1e-9);o.lb-=1e-12*(fabs(v)+fabs(K)+L+TL);o.val=guide?ub(full)*(lo(full)<0?-1:1):0;if(!std::isfinite(o.lb))o.lb=-INFINITY;return o;}
static int count(const Box&b){int n=0;for(int i=DROP;i<4;i++)if(.5*(b.l[i]+b.h[i])<THR)n++;return n;}
// guide: tries the values of n; the conditions on c only save time (an n that can hardly succeed is not tried)
static Out choose(const Box&b,double need,Opt*op,int&n){double c[4];for(int i=0;i<4;i++)c[i]=.5*(b.l[i]+b.h[i]);int m=4-DROP,L[7]={b.n>=0?b.n:count(b),count(b),0,1,2,3,4};Out best;double sc=-INFINITY;n=-1;
  for(int q=0;q<7;q++){int k=L[q];bool old=k>m;for(int t=0;t<q;t++)if(L[t]==k)old=true;if(old)continue;if(q>1&&((k>0&&c[4-k]>1.3)||(k<m&&c[3-k]<.12)))continue;
    Opt o2[41];Out o=eval<double>(b,k,o2,true);double z=o.val>0&&std::isfinite(o.val)?o.lb/o.val:-1e300;if(o.lb>need)z=INFINITY;if(n<0||z>sc){sc=z;best=o;n=k;memcpy(op,o2,sizeof o2);}if(o.lb>need)break;}
  return best;}
// value of f at a point (here S = the indices with c_i < THR), as a ball (all terms), for the test of failures and for the self test
static R point(const double*c){int S=0;double lost=0;for(int i=DROP;i<4;i++)if(c[i]<THR){S|=1<<i;lost+=2*max(0.,-log2(c[i]));}PREC=(slong)(90+lost);Pt<R> p;for(int i=0;i<4;i++)p.a[i]=R(c[i]);R A(c[4]),B(c[5]);sc(A,p.s[1],p.c[1]);sc(B,p.s[2],p.c[2]);sc(A+B,p.s[3],p.c[3]);
  for(int k=1;k<4;k++)p.c[k]=p.c[k]*R(FAC);R h(0.);R g[4];for(int k=1;k<4;k++)g[k]=k==3?p.c[k]:-p.c[k];
  for(const Raw&w:GR[DROP][0].size()?vector<Raw>([]{vector<Raw> v;for(Grp&u:GR[DROP][0])v.push_back(u.raw[0]);return v;}()):vector<Raw>()){R m(0.);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(w.n[i]&&w.n[j]){R t=p.a[i]*p.a[j]*R(double(w.n[i]*w.n[j]));m=m+(i==j?t:t*g[i^j]);}h=h+ex(-m)*R(w.c);}
  for(int i=0;i<4;i++)if(S>>i&1)h=h*inv(p.a[i])*inv(p.a[i]);return h;}
static bool outside(const Box&x){const double e=1e-9;for(int i=DROP;i<3;i++)if(x.h[i]<x.l[i+1])return true;if(x.l[1]>x.h[2]+x.h[3]+4.5+e)return true;if(!DROP&&x.l[0]>x.h[1]+x.h[2]+x.h[3]+8+e)return true;return x.l[4]+x.l[5]>3.141592653589794+e;}
static vector<Box> start(){int N[6]={DROP?1:12,7,5,5,5,5};double W[6]={2.4,1.8,.8,.8,.6284,.6284};vector<Box> v;long tot=1;for(int n:N)tot*=n;for(long k=0;k<tot;k++){long x=k;Box b;for(int i=0;i<6;i++){int j=x%N[i];x/=N[i];b.l[i]=j*W[i];b.h[i]=(j+1)*W[i];}
    if(DROP){b.l[0]=0;b.h[0]=0;}if(outside(b))continue;if(DROP||b.l[0]+b.l[1]+b.l[2]+b.l[3]>0){v.push_back(b);continue;}
    for(int z=0;z<64;z++){Box y=b;for(int i=0;i<6;i++)(z>>i&1?y.l[i]:y.h[i])=.5*(b.l[i]+b.h[i]);if(!outside(y))v.push_back(y);}} // the boxes at a = 0 need the longest computation: cut into 64
  unsigned long long s=20261223;for(size_t i=v.size()-1;i>0;i--){s=s*6364136223846793005ULL+1442695040888963407ULL;std::swap(v[i],v[(s>>33)%(i+1)]);}return v;}
static int pick(const Out&o){int s=-1;double z=-1;for(int i=DROP;i<6;i++){double q=std::isfinite(o.w[i])?o.w[i]:1e300;if(q>z){z=q;s=i;}}return s;}
static double el(){static auto t0=std::chrono::steady_clock::now();return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();}
// two-variable lemma for 0.48 <= b <= 2 (b <= 0.48 is done by hand): with N = (exp(-(x-b)^2)+exp(-(x+b)^2))/2 - exp(-x^2-b^2) and P = 1-exp(-b^2):
//   (1/2+exp(-x^2)) P - N > 0 for 0 <= x <= 6,  0.381 P - N > 0 for 2.6 <= x <= 6. Mean value form, balls for the derivatives.
static R ball(double l,double h){arf_t p,q;arf_init(p);arf_init(q);arf_set_d(p,l);arf_set_d(q,h);R r;arb_set_interval_arf(r.x,p,q,PREC);arf_clear(p);arf_clear(q);return r;}
static bool lemma(long&n){PREC=64;n=0;for(int t=0;t<2;t++){struct B2{double a,b,c,d;};vector<B2> st{{.48,2,t?2.6:0,6}};while(!st.empty()){B2 q=st.back();st.pop_back();n++;double mb=.5*(q.a+q.b),mx=.5*(q.c+q.d);
      auto G=[&](const R&b,const R&x,R*db,R*dx){R u=x-b,v=x+b,e1=ex(-(u*u)),e2=ex(-(v*v)),ez=ex(-(x*x)),eb=ex(-(b*b)),e3=ez*eb,h(.5),P=R(1.)-eb,k=t?R(381.)*inv(R(1000.)):h+ez;
        if(db){*db=k*R(2.)*b*eb-(u*e1-v*e2+R(2.)*b*e3);*dx=(t?R(0.):-(R(2.)*x*ez))*P-(-(u*e1)-v*e2+R(2.)*x*e3);}return k*P-(h*(e1+e2)-e3);};
      R db,dx;G(ball(q.a,q.b),ball(q.c,q.d),&db,&dx);R g=G(R(mb),R(mx),0,0);double rb=max(q.b-mb,mb-q.a),rx=max(q.d-mx,mx-q.c);if(lo(g)-(ub(db)*rb+ub(dx)*rx)*(1+1e-9)>0)continue;if(hi(g)<=0||q.b-q.a<1e-6)return false;
      if(ub(db)*rb>ub(dx)*rx){st.push_back({q.a,mb,q.c,q.d});st.push_back({mb,q.b,q.c,q.d});}else{st.push_back({q.a,q.b,q.c,mx});st.push_back({q.a,q.b,mx,q.d});}}}return true;}
int main(int ac,char**av){const char*mode=ac>1?av[1]:"self";long part=ac>2?atol(av[2]):0,np=ac>3?atol(av[3]):1;double lim=ac>4?atof(av[4]):1.5;arf_init(TMP);tables();el();auto is=[&](const char*s){return!strcmp(mode,s);};
  if(is("lemma")){long n;bool ok=lemma(n);printf("LINE mode=lemma part=0 of=1 boxes=%ld status=%s\n",n,ok?"CERTIFIED":"FAILED");return ok?0:1;}
  if(is("three"))DROP=1;if(is("control"))FAC=1.25;double need=DROP?1e-3:0;
  if(is("self")){unsigned long long s=99;auto U=[&](double a,double b){s=s*6364136223846793005ULL+1442695040888963407ULL;return a+(b-a)*((s>>11)*0x1p-53);};bool ok=true;
    {double c[6]={0x1p-12,0x1p-12,0x1p-12,0x1p-12,M_PI/3,M_PI/3};R f=point(c);double l=lo(f),h=hi(f);bool g=l>3.7499&&h<3.7501;ok&=g;printf("limit at small equal masses and equal angles: %.9f (exact 15/4) %s\n",l,g?"ok":"WRONG");}
    for(DROP=0;DROP<2;DROP++){long bad=0,n=0,pos=0;double wm=0;for(int t=0;t<(DROP?160:400);t++){double c[6];c[3]=U(0,3)*U(0,1);c[2]=c[3]+U(0,4-c[3])*U(0,1);c[1]=c[2]+U(0,c[3]+4.5)*U(0,1);c[0]=DROP?0:c[1]+U(0,c[2]+c[3]+8)*U(0,1)*U(0,1);c[4]=U(0,M_PI);c[5]=U(0,M_PI-c[4]);double wd=pow(10,U(-2,-.2));
      Box x;for(int i=0;i<6;i++){double q=wd*U(0,1);x.l[i]=max(0.,c[i]-q);x.h[i]=c[i]+q;}if(DROP)x.l[0]=x.h[0]=0;Opt op[41];int k=t%(5-DROP),S=0;for(int i=4-k;i<4;i++)S|=1<<i;eval<double>(x,k,op,true);Out o=eval<R>(x,k,op,false);if(o.lb>0)pos++;
      for(int u=0;u<6;u++){double y[6];for(int i=0;i<6;i++)y[i]=u<3?(U(0,1)<.5?x.l[i]:x.h[i]):U(x.l[i],x.h[i]);bool z=false;for(int i=DROP;i<4;i++)if(y[i]==0)z=true;if(z)continue;R f=point(y);for(int i=DROP;i<4;i++){bool in=S>>i&1,sm=y[i]<THR;if(in&&!sm)f=f*inv(R(y[i]))*inv(R(y[i]));if(!in&&sm)f=f*R(y[i])*R(y[i]);}
        n++;if(hi(f)<o.lb)bad++;if(o.lb>0)wm=max(wm,o.lb/hi(f));}}ok&=!bad;printf("%s: lower bound above the value at %ld of %ld points (must be 0); positive bound in %ld boxes; largest ratio bound/value %.4f\n",DROP?"three charges":"four charges",bad,n,pos,wm);}
    for(DROP=0;DROP<2;DROP++){vector<Box> V=start();long miss=0;for(int t=0;t<4000;t++){double p[6],g=pow(U(0,1),3);p[3]=U(0,4)*g;p[2]=p[3]+U(0,4-p[3])*g;p[1]=p[2]+U(0,p[3]+4.5)*g;p[0]=DROP?0:p[1]+U(0,p[2]+p[3]+8)*g;p[4]=U(0,M_PI);p[5]=U(0,M_PI-p[4]);
      bool f=false;for(const Box&x:V){f=true;for(int i=0;i<6;i++)f=f&&x.l[i]<=p[i]&&p[i]<=x.h[i];if(f)break;}if(!f)miss++;}printf("start boxes, %s: %ld of 4000 points of the set not covered (must be 0)\n",DROP?"three charges":"four charges",miss);ok&=!miss;}
    printf("LINE mode=self part=0 of=1 boxes=0 status=%s\n",ok?"CERTIFIED":"FAILED");return ok?0:1;}
  vector<Box> V=start(),st;Opt op[41];
  if(is("print")){unsigned long long s=4711+part;auto rn=[&]{s=s*6364136223846793005ULL+1442695040888963407ULL;return s>>33;};for(int t=0;t<400;t++){Box x=V[rn()%V.size()];int dep=rn()%40;for(int q=0;q<dep;q++){int n;Out o=choose(x,need,op,n);x.n=n;int d=pick(o);double m=.5*(x.l[d]+x.h[d]);if(rn()&1)x.h[d]=m;else x.l[d]=m;}
      if(outside(x))continue;int n=t%5;eval<double>(x,n,op,true);Out o=eval<R>(x,n,op,false);printf("BOX %d",n);for(int i=0;i<6;i++)printf(" %.17g %.17g",x.l[i],x.h[i]);printf(" %.17g\n",o.lb);}return 0;}
  if(is("size")){unsigned long long s=77;auto rn=[&]{s=s*6364136223846793005ULL+1442695040888963407ULL;return s>>33;};double A=0,B=0,by[5]={0,0,0,0,0},rj=0,K=part<0?(double)V.size():1;long n=0,ev=0;
    while(el()<lim){Box x=V[part<0?rn()%V.size():part%V.size()];double w=1,t=0;for(;;){if(outside(x))break;ev++;t+=w;int k;Out o=choose(x,need,op,k);x.n=k;if(o.lb>need){if(eval<R>(x,k,op,false).lb>need){by[k]+=w;break;}rj+=w;}int d=pick(o);double m=.5*(x.l[d]+x.h[d]);if(rn()&1)x.h[d]=m;else x.l[d]=m;w*=2;}n++;A+=t;B+=t*t;}
    double me=A/n,sd=sqrt(max(0.,B/n-me*me)/n);printf("estimate for %s: %.3g boxes (statistical error %.2g, %ld descents), rejected by Arb after the guide %.2g, %.0f microseconds a box here, %.3g core hours; accepted with n = 0..4:",part<0?"all start boxes":"one start box",me*K,sd*K,n,rj*K/n,el()/ev*1e6,me*K*el()/ev/3600);for(double z:by)printf(" %.2g",z*K/n);puts("");return 0;}
  if(is("control")){double y[6]={3.6,2.7,2,.4,2.1994,.3142};for(size_t q=0;q<V.size();q++){bool in=true;for(int i=0;i<6;i++)in=in&&V[q].l[i]<=y[i]&&y[i]<=V[q].h[i];if(in)std::swap(V[0],V[q]);}} // the centre of this box is in the set and the changed function is about -1.0 there
  long nb=0,leaves=0,done=0,mine=0;double mn=1e300;int status=0;char msg[300]="";
  for(size_t q=0;q<V.size()&&!status;q++){if((long)(q%np)!=part)continue;mine++;st.assign(1,V[q]);while(!st.empty()){if((nb&63)==0&&el()>lim){status=2;break;}Box x=st.back();st.pop_back();if(outside(x))continue;nb++;int k;Out o=choose(x,need,op,k);x.n=k;
      if(o.lb>need){Out z=eval<R>(x,k,op,false);if(z.lb>need){leaves++;mn=min(mn,z.lb);continue;}}
      double c[6],w=0;for(int i=0;i<6;i++){c[i]=.5*(x.l[i]+x.h[i]);w=max(w,x.h[i]-x.l[i]);}
      Box z0;for(int i=0;i<6;i++)z0.l[i]=z0.h[i]=c[i]; // a box whose centre is not in the set is never called a failure, it is cut again
      if(!(o.val>need+1e-6)&&!outside(z0)){R f=point(c);if(hi(f)<=need){status=1;snprintf(msg,sizeof msg," value<=%.4g at a=(%.5f,%.5f,%.5f,%.5f) A=%.5f B=%.5f",hi(f),c[0],c[1],c[2],c[3],c[4],c[5]);break;}}
      if(w<1e-5){status=1;snprintf(msg,sizeof msg," box too small at a=(%.5f,%.5f,%.5f,%.5f) A=%.5f B=%.5f",c[0],c[1],c[2],c[3],c[4],c[5]);break;}
      int s=pick(o);Box y=x;double m=.5*(x.l[s]+x.h[s]);x.h[s]=m;y.l[s]=m;st.push_back(x);st.push_back(y);}if(!status)done++;}
  const char*res=status==0?"CERTIFIED":status==1?"FAILED":"INCOMPLETE";printf("LINE mode=%s part=%ld of=%ld starts=%zu mine=%ld finished=%ld boxes=%ld evaluations=%ld accepted=%ld smallest=%.3g seconds=%.0f status=%s%s\n",mode,part,np,V.size(),mine,done,nb,evals,leaves,mn,el(),res,msg);
  return is("control")?(status==1?0:1):(status?1:0);}
