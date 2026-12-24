// Control for the comparison of harmonics itself: direct solution of the static master equation for l = 2, 3, 4, floating point, no other formula of the certificates.
// r u' = P/f, r P' = (N-2N w)P + U u, w = B s/(1+B s), U = (l(l+N)/n)(n-2N w), B = n A/(2m), m = (l-1)(l+n), A^2-(n+1)xA-4mq = 0, s = r^-N, x = 1+q-lambda.
// The harmonic l grows if and only if the solution that is regular at the hole changes sign or tends to minus infinity at the outer horizon.
// (1) On the curve where l = 2 is critical neither l = 3 nor l = 4 may grow. (2) Near the extremal hole with q = 14/(3D-4), D >= 9, l = 3 must grow; so the program is able to see growth of l = 3.
#include <cstdio>
#include <cstdlib>
#include <cmath>
static int grows(int n,int l,double la,double q,double k1){int N=n-1;double x=1+q-la,m=(l-1.)*(l+n),A=((n+1)*x+sqrt((n+1.)*(n+1)*x*x+16*m*q))/2,B=n*A/(2*m),ka=l*(l+N)/(double)n; // 1 grows, 0 not, -1 not decided

  auto F=[&](double y){double v=-expm1(-N*log1p(y));return v*(k1+2*la/N)+q*v*v-la*y*(2+y);};
  auto rhs=[&](double y,double u,double P,double&a,double&b){double s=exp(-N*log1p(y)),w=B*s/(1+B*s);a=P/(F(y)*(1+y));b=((N-2*N*w)*P+ka*(n-2*N*w)*u)/(1+y);};
  double y=1e-6*k1,w=B/(1+B),P=ka*(n-2*N*w)*y,u=1;for(long i=0;i<3000000;i++){double f0=F(y),d=1e-6*y,fp=(F(y+d)-f0)/d;double h=fmin(.003/N,.01*y);h=fmin(h,.01*f0/fmax(fabs(fp),1e-300));if(!(f0>0))return -1;if(fp<0&&f0<1e-7*k1)break;
    double a1,b1,a2,b2,a3,b3,a4,b4;rhs(y,u,P,a1,b1);rhs(y+h/2,u+h/2*a1,P+h/2*b1,a2,b2);rhs(y+h/2,u+h/2*a2,P+h/2*b2,a3,b3);rhs(y+h,u+h*a3,P+h*b3,a4,b4);u+=h/6*(a1+2*a2+2*a3+a4);P+=h/6*(b1+2*b2+2*b3+b4);y+=h;if(u<=0)return 1;if(u>1e200){u*=1e-200;P*=1e-200;}}
  return P<0?1:0;}
int main(){int bad=0,crit=0,ext=0;int ns[]={6,7,8,9,10,11,12,13,14,15,30,60,100};
  for(int n:ns){int N=n-1,c=0;double qmin=9,qmax=0;for(int i=0;i<10;i++){double la=.03*pow(.93/.03,i/9.)*(n>20?.98:.9);double kt=1-la*(n+1.)/N;if(kt<=0)continue; // fixed lambda: k1 = kt-q, extremal at q = kt; l = 2 grows near extremality
      double a=kt*.02,b=kt*(1-2e-4);if(grows(n,2,la,b,kt-b)!=1)continue;double lo=a,hi=b;if(grows(n,2,la,lo,kt-lo)!=0)continue;for(int j=0;j<26;j++){double m=.5*(lo+hi);(grows(n,2,la,m,kt-m)==1?hi:lo)=m;}
      int g3=grows(n,3,la,hi,kt-hi),g4=grows(n,4,la,hi,kt-hi);c++;crit++;qmin=fmin(qmin,hi/kt);qmax=fmax(qmax,hi/kt);if(g3!=0||g4!=0){bad++;printf("  n %d lambda %.4f q %.6f: l = 3 %d, l = 4 %d\n",n,la,hi,g3,g4);}}
    int e3=-2,e2=-2;if(n>=7){double q=14./(3*(n+2)-4),k1=1e-5,la=(1-q-k1)*N/(n+1.);e3=grows(n,3,la,q,k1);e2=grows(n,2,la,q,k1);ext++;if(e3!=1||e2!=1)bad++;}
    printf("n %d: critical holes of l = 2 tested %d (q/q_ext %.4f to %.4f), l = 3 and 4 do not grow there; near extremal, q = 14/(3D-4): l = 2 %d, l = 3 %d\n",n,c,qmin,qmax,e2,e3);if(c<5)bad++;}
  printf("RESULT control l = 3: critical holes %d, extremal holes %d, wrong %d %s\n",crit,ext,bad,bad?"FAILED":"OK");return bad?1:0;}
