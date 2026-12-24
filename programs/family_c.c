/* Test of the one-parameter family of S-deformations (constant C) for Gauss-Bonnet-de Sitter holes: largest a for which some C works, l=2,
   against the numerical threshold; and scan of "l=2 stable => l=3..8 stable" on random holes with 1/T convex. Floating point. */
#define main main_old
#include "thresholds_ds.c"
#undef main
#include <stdlib.h>
static double bestC; 
static double margin(double C,double R,int N){ double mn=1e9; int i; for(i=0;i<=N;i++){ double r=1+(R-1)*(0.5-0.5*cos(M_PI*i/N)); B b=bg(r); if(i==0||i==N)b.f=0;
   double d=2./n*(b.X-n), J=b.rho/b.tau, Z=2*b.f+d+C*b.H, v; if(Z<=0) v=-1; else v=(J*Z*Z-2*b.X*(C*C*b.H+C*d))/(Z*Z); if(v<mn)mn=v; } return mn; }
static int stabC(int nn,double aa,double R,int l){ int i; double b=-1e9; setup(nn,aa,R,l); for(i=0;i<=600;i++){ double C=i==0?0:exp(-9+12.*i/600); double v=margin(C,R,60); if(v>b){b=v;bestC=C;} } return b>=-1e-12; }
int main(int argc,char**argv){ double rt[]={0.99,0.957,0.912,0.845,0.768,0.7,0.6,0.5,0.4,0.3,0.2,0.1,0.01}; int nn,i,k;
  for(nn=3;nn<=9;nn++){ printf("D=%d: rh/rc, a_stable(T power convex), a_stable(family C) [C*m/2], a_crit(l=2), a_unstable(u=1)\n",nn+2);
   for(i=0;i<13;i++){ double R=1/rt[i],v[4]={-1,-1,-1,-1},cb=0; int j; for(j=0;j<4;j++){ double prev=0,lo,hi; for(k=1;k<=50;k++){ double aa=0.01*pow(1.25,k); int bad;
       #define BAD(x) (j==0?thor(x,R,nn)>tc(nn,2): j==1?!stabC(nn,x,R,2): j==2?unstable(nn,x,R,2,300): E1(nn,x,R,2)<0)
       bad=BAD(aa); if(bad){ lo=prev;hi=aa; int q; for(q=0;q<22;q++){double mid=.5*(lo+hi); if(BAD(mid))hi=mid; else lo=mid;} v[j]=lo; if(j==1){stabC(nn,lo,R,2);cb=bestC*m/2;} break;} prev=aa; } }
     printf("  %.3f  %9.5f  %9.5f [%.3f]  %9.5f  %9.5f\n",rt[i],v[0],v[1],cb,v[2],v[3]); } }
  srand(7); int tot=0,viol=0,st2=0; for(k=0;k<20000;k++){ int nm=3+rand()%8,l; double aa=exp(-3+7.*rand()/RAND_MAX), R=1/(0.05+0.94*rand()/RAND_MAX); double t; setup(nm,aa,R,2); t=thor(aa,R,nm); if(lam<=0) continue; if(nm==3&&t>1) continue; tot++; if(unstable(nm,aa,R,2,120)) continue; st2++; for(l=3;l<=8;l++) if(unstable(nm,aa,R,l,120)){viol++; printf("violation n=%d a=%g R=%g l=%d t=%g\n",nm,aa,R,l,t);break;} }
  printf("random holes with 1/T convex: %d, l=2 stable: %d, some l=3..8 unstable among them: %d\n",tot,st2,viol); return 0; }
