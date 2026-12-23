// Rank three, floating point (decides nothing): Levenberg-Marquardt from random starts for the 20 equations in 15 letters.
// Letters: Q = diag(q1,q2,q3), P (6), sg = F0/det(P)^(1/2), t, d (a unit vector), lam, T, L = Lambda.  F4 is given by G = [a]x Q^-1, a = (lam - cof Q) d / det(P)^(1/2); F2 is solved from the linear equation of the B-field.
// The program is started by rank3_search.py.  Use: rank3_search starts seed signT signL output     (L = signL fixed; writes the 17 letters of each zero)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
template<int K> struct RD{double v,d[K];RD(double a=0):v(a){memset(d,0,sizeof d);} };
#define OP(s) template<int K> inline RD<K> operator s(const RD<K>&a,const RD<K>&b){RD<K> c;c.v=a.v s b.v;for(int k=0;k<K;k++)c.d[k]=a.d[k] s b.d[k];return c;}
OP(+) OP(-)
template<int K> inline RD<K> operator-(const RD<K>&a){RD<K> c;c.v=-a.v;for(int k=0;k<K;k++)c.d[k]=-a.d[k];return c;}
template<int K> inline RD<K> operator*(const RD<K>&a,const RD<K>&b){RD<K> c;c.v=a.v*b.v;for(int k=0;k<K;k++)c.d[k]=a.d[k]*b.v+a.v*b.d[k];return c;}
template<int K> inline RD<K> inv(const RD<K>&a){RD<K> c;c.v=1/a.v;double m=-c.v*c.v;for(int k=0;k<K;k++)c.d[k]=m*a.d[k];return c;}
template<int K> inline double mag(const RD<K>&a){return a.v*a.v;}
template<class S> struct M3{S a[3][3]; S&operator()(int i,int j){return a[i][j];} const S&operator()(int i,int j)const{return a[i][j];}};
template<class S> M3<S> operator*(const M3<S>&a,const M3<S>&b){M3<S> c;for(int i=0;i<3;i++)for(int j=0;j<3;j++)c(i,j)=a(i,0)*b(0,j)+a(i,1)*b(1,j)+a(i,2)*b(2,j);return c;}
template<class S> M3<S> operator+(const M3<S>&a,const M3<S>&b){M3<S> c;for(int i=0;i<3;i++)for(int j=0;j<3;j++)c(i,j)=a(i,j)+b(i,j);return c;}
template<class S> M3<S> operator-(const M3<S>&a,const M3<S>&b){M3<S> c;for(int i=0;i<3;i++)for(int j=0;j<3;j++)c(i,j)=a(i,j)-b(i,j);return c;}
template<class S> M3<S> sc(const S&s,const M3<S>&b){M3<S> c;for(int i=0;i<3;i++)for(int j=0;j<3;j++)c(i,j)=s*b(i,j);return c;}
template<class S> M3<S> tp(const M3<S>&b){M3<S> c;for(int i=0;i<3;i++)for(int j=0;j<3;j++)c(i,j)=b(j,i);return c;}
template<class S> S tr(const M3<S>&b){return b(0,0)+b(1,1)+b(2,2);}
template<class S> M3<S> cof2(const M3<S>&A,const M3<S>&B){M3<S> c;for(int i=0;i<3;i++)for(int j=0;j<3;j++){int p=(i+1)%3,q=(i+2)%3,r=(j+1)%3,s=(j+2)%3;c(i,j)=A(p,r)*B(q,s)-A(p,s)*B(q,r)-A(q,r)*B(p,s)+A(q,s)*B(p,r);}return c;}
static const int NEQ=21;
template<class S> struct Fld{M3<S> b,H;S h,F,n2,n4,nH,det;};
template<class S> void resid(const S*x,S*o,Fld<S>*fo=0){
  S one(1.),half(.5); M3<S> Q,P,R,I; for(int i=0;i<3;i++){Q(i,i)=x[i];I(i,i)=one;P(i,i)=x[3+i];}
  P(0,1)=P(1,0)=x[6];P(0,2)=P(2,0)=x[7];P(1,2)=P(2,1)=x[8]; S sg=x[9],t=x[10],lam=x[14],T=x[15],L=x[16]; const S*d=x+11;
  M3<S> co=sc(half,cof2(P,P)); S det=P(0,0)*co(0,0)+P(0,1)*co(0,1)+P(0,2)*co(0,2),c=inv(det); R=sc(c,co); S F=sg*sg*det;
  S a[3]={(lam-x[1]*x[2])*d[0],(lam-x[0]*x[2])*d[1],(lam-x[0]*x[1])*d[2]}; S qi[3]={inv(x[0]),inv(x[1]),inv(x[2])};
  M3<S> g; g(0,1)=a[2]*qi[1];g(1,0)=-(a[2]*qi[0]);g(1,2)=a[0]*qi[2];g(2,1)=-(a[0]*qi[1]);g(2,0)=a[1]*qi[0];g(0,2)=-(a[1]*qi[2]);
  M3<S> QP=Q*P,PQ=P*Q,Q2=Q*Q; S iF=inv(F),h0=-t;
  // linear equation for b: A b = -h0 I
  auto lin=[&](const M3<S>&b,M3<S>&H,S&hh){H=sc(tr(b),Q)-b*Q-Q*tp(b);hh=tr(b);M3<S> r=sc(hh+c*tr(QP*H),I)-sc(c,H*PQ+P*H*Q)+sc(F,b*R)-sc(sg,cof2(b,g));return r;};
  S A[9][10]; for(int k=0;k<9;k++){M3<S> e,H;S hh;e(k/3,k%3)=one;M3<S> r=lin(e,H,hh);for(int m=0;m<9;m++)A[m][k]=r(m/3,m%3);}
  for(int m=0;m<9;m++)A[m][9]=(m%4==0)?-h0:S(0.);
  for(int k=0;k<9;k++){int p=k;for(int m=k+1;m<9;m++)if(mag(A[m][k])>mag(A[p][k]))p=m;if(p!=k)for(int j=k;j<10;j++)std::swap(A[p][j],A[k][j]);S iv=inv(A[k][k]);for(int j=k+1;j<10;j++)A[k][j]=A[k][j]*iv;for(int m=k+1;m<9;m++){S f=A[m][k];for(int j=k+1;j<10;j++)A[m][j]=A[m][j]-f*A[k][j];}}
  M3<S> b,H;S hh,y[9];for(int k=8;k>=0;k--){S s=A[k][9];for(int j=k+1;j<9;j++)s=s-A[k][j]*y[j];y[k]=s;b(k/3,k%3)=s;} lin(b,H,hh); S h=hh+h0;
  M3<S> X=g*R,bR=b*R,W=bR*tp(b),V=X*tp(g),HPH=sc(c*iF,H*P*H); S w2=tr(W),w4=tr(V),nHp=tr(HPH),hs=h*h*iF,nH=hs+nHp;
  M3<S> Y=Q*X-sc(c*inv(sg),H*tp(b)); int e=0; for(int k=0;k<3;k++){int p=(k+1)%3,q=(k+2)%3;o[e++]=Y(p,q)-Y(q,p)-T*d[k];}
  o[e++]=F-S(6.)*L-T-nH-w4; o[e++]=t-S(4.)*L-T-F-w2-w4;
  M3<S> r1=sc(half,P-sc(tr(P),I))-sc(S(2.),Q)+sc(half,cof2(R,Q2))-sc(half,Q*(sc(tr(R),I)-R)*Q);
  M3<S> E1=r1-sc(half,HPH+W-V)+sc(L+half*(F+w2-hs),I); 
  for(int i=0;i<3;i++)for(int j=i;j<3;j++)o[e++]=E1(i,j)+half*T*d[i]*d[j];
  M3<S> r0=sc(half,I)+sc(half,R*Q2*R-sc(tr(Q2),R*R))+sc(c,Q*P*Q)-sc(half*c*tr(QP*QP),R)+R*cof2(Q,Q)*R;
  M3<S> E0=r0-sc(half,tp(bR)*bR-sc(c*iF,H*H)+sc(nHp+w4,R)-tp(X)*X)-sc(L+half*T,R); M3<S> PE=P*E0; for(int i=0;i<3;i++)for(int j=0;j<3;j++)o[e++]=PE(i,j);
  o[e++]=d[0]*d[0]+d[1]*d[1]+d[2]*d[2]-one;
  if(fo){fo->b=b;fo->H=H;fo->h=h;fo->F=F;fo->n2=w2;fo->n4=w4;fo->nH=nH;fo->det=det;}
}
static const int N=17,M=NEQ+1; typedef RD<N> R; static double LS=1;
// z = q (3), Cholesky factor of P (6), sg, t, d (3), lam, T, L
void ev(const double*z,double*f,double*J){R y[N],x[17],o[NEQ];for(int i=0;i<N;i++){y[i]=R(z[i]);y[i].d[i]=1;}
 for(int i=0;i<3;i++)x[i]=y[i];const R*l=y+3;x[3]=l[0]*l[0];x[4]=l[1]*l[1]+l[2]*l[2];x[5]=l[3]*l[3]+l[4]*l[4]+l[5]*l[5];x[6]=l[0]*l[1];x[7]=l[0]*l[3];x[8]=l[1]*l[3]+l[2]*l[4];for(int i=9;i<17;i++)x[i]=y[i];
 resid(x,o);for(int m=0;m<NEQ;m++){f[m]=o[m].v;for(int k=0;k<N;k++)J[m*N+k]=o[m].d[k];}R n=x[16]-R(LS);f[NEQ]=n.v;for(int k=0;k<N;k++)J[NEQ*N+k]=n.d[k];}
double nrm(const double*f,int m){double s=0;for(int i=0;i<m;i++)s+=f[i]*f[i];return s;}
bool chol(double*A,double*b,int n){for(int j=0;j<n;j++){double s=A[j*n+j];for(int k=0;k<j;k++)s-=A[j*n+k]*A[j*n+k];if(!(s>0))return false;double d=sqrt(s);A[j*n+j]=d;for(int i=j+1;i<n;i++){double t=A[i*n+j];for(int k=0;k<j;k++)t-=A[i*n+k]*A[j*n+k];A[i*n+j]=t/d;}}
 for(int i=0;i<n;i++){for(int k=0;k<i;k++)b[i]-=A[i*n+k]*b[k];b[i]/=A[i*n+i];}for(int i=n-1;i>=0;i--){for(int k=i+1;k<n;k++)b[i]-=A[k*n+i]*b[k];b[i]/=A[i*n+i];}return true;}
double lm(double*z,int its,double sT,double sL){double f[M],J[M*N],g[N],H[N*N],A[N*N],y[N],mu=1;ev(z,f,J);double c=nrm(f,M);int slow=0;
 for(int it=0;it<its;it++){if(!(c<1e30))return 1e99;for(int a=0;a<N;a++){g[a]=0;for(int m=0;m<M;m++)g[a]+=J[m*N+a]*f[m];for(int b=0;b<=a;b++){double s=0;for(int m=0;m<M;m++)s+=J[m*N+a]*J[m*N+b];H[a*N+b]=H[b*N+a]=s;}}
  bool good=false;for(int tr=0;tr<9;tr++){memcpy(A,H,sizeof H);for(int a=0;a<N;a++)A[a*N+a]+=mu*(H[a*N+a]+1e-3);memcpy(y,g,sizeof g);if(chol(A,y,N)){for(int a=0;a<N;a++)y[a]=z[a]-y[a];if((sT==0||y[15]*sT>0)&&(sL==0||y[16]*sL>0)){double f2[M],J2[M*N];ev(y,f2,J2);double c2=nrm(f2,M);if(c2<c){slow=(c2>.995*c)?slow+1:0;memcpy(z,y,sizeof y);memcpy(f,f2,sizeof f);memcpy(J,J2,sizeof J);c=c2;mu=std::max(mu/6,1e-15);good=true;break;}}}mu*=5;}
  if(!good||c<1e-24||slow>25)break;}return c;}
int main(int c,char**a){long ns=atol(a[1]);std::mt19937_64 g(atoi(a[2]));double sT=atof(a[3]),sL=atof(a[4]);LS=sL;FILE*fo=fopen(a[5],"w");std::normal_distribution<double>nd;std::uniform_real_distribution<double>u(0,1);
 std::vector<double>cs;int hit=0;for(long st=0;st<ns;st++){double z[N];for(int i=0;i<3;i++)z[i]=nd(g)*exp(1.2*nd(g))*2;double s=0;for(int i=3;i<9;i++){z[i]=nd(g);s+=z[i]*z[i];}double tp=exp(1.5+3.2*u(g));for(int i=3;i<9;i++)z[i]*=sqrt(tp/s);double det=pow(z[3]*z[5]*z[8],2);z[9]=(u(g)<.5?-1:1)*exp(.8+.7*nd(g))/sqrt(det+.1);z[10]=30*exp(nd(g));s=0;for(int i=11;i<14;i++){z[i]=nd(g);s+=z[i]*z[i];}for(int i=11;i<14;i++)z[i]/=sqrt(s);z[14]=nd(g)*5*exp(nd(g));z[15]=(sT?sT:(u(g)<.5?-1:1))*exp(1+1.5*nd(g));z[16]=LS=(sL?sL:(u(g)<.5?-1:1));
  
  double k=lm(z,150,sT,sL);cs.push_back(k);if(k<1e-18){hit++;for(double v:z)fprintf(fo,"%.17g ",v);fprintf(fo,"\n");}}
 fclose(fo);std::sort(cs.begin(),cs.end());printf("starts %ld zeros %d sum of squares: smallest %.2g, 5%% %.2g, median %.2g\n",ns,hit,cs[0],cs[cs.size()/20],cs[cs.size()/2]);return 0;}
