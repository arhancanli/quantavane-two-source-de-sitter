/* s = C H r^k: largest a with some (C,k) valid, l=2, against the numerical threshold. Floating point. */
#define main main_old
#include "thresholds_ds.c"
#undef main
static double bC,bk; static double tab[80][7]; static int NN=48;
static void fill(double R){ int i; for(i=0;i<=NN;i++){ double r=1+(R-1)*(0.5-0.5*cos(M_PI*i/NN)); B b=bg(r); if(i==0||i==NN)b.f=0; tab[i][0]=log(r);tab[i][1]=b.f;tab[i][2]=2./n*(b.X-n);tab[i][3]=b.rho/b.tau;tab[i][4]=b.H;tab[i][5]=b.X; } }
static double marg(double C,double k){ double mn=1e9; int i; for(i=0;i<=NN;i++){ double*b=tab[i],s=C*b[4]*exp(k*b[0]),Z=2*b[1]+b[2]+s,v; if(Z<=0)return -1; v=(b[3]*b[4]*Z*Z-2*b[5]*s*(s+b[2]+k*b[1]))/(b[4]*(Z*Z+s*s)); if(v<mn){mn=v; if(mn<-0.5)return mn;} } return mn; }
static int stab(int nn,double aa,double R,int l){ setup(nn,aa,R,l); fill(R); int i,j; double best=-1e9; for(j=0;j<=40;j++){ double k=-2+0.4*j; for(i=0;i<=120;i++){ double C=exp(-10+12.*i/120), v=marg(C,k); if(v>best){best=v;bC=C;bk=k;} } }
  double hC=0.05,hk=0.2; for(i=0;i<60;i++){ int im=0; double c0=bC,k0=bk,v; int a1,b1; for(a1=-1;a1<=1;a1++)for(b1=-1;b1<=1;b1++){ v=marg(c0*exp(a1*hC),k0+b1*hk); if(v>best){best=v;bC=c0*exp(a1*hC);bk=k0+b1*hk;im=1;} } if(!im){hC/=2;hk/=2;} } return best>=-1e-10; }
int main(){ double rt[]={0.99,0.912,0.845,0.768,0.7,0.6,0.5,0.4,0.3,0.2,0.05}; int nn,i,k;
  for(nn=3;nn<=9;nn++){ printf("D=%d: rh/rc, a_stable(C,k), a_crit(l=2), ratio, C*m/2, k\n",nn+2);
   for(i=0;i<11;i++){ double R=1/rt[i],v[2]={-1,-1},c1=0,k1=0; int j; for(j=0;j<2;j++){ double prev=0,lo,hi; for(k=1;k<=24;k++){ double aa=0.03*pow(1.5,k); int bad;
       #define BAD(x) (j==0?!stab(nn,x,R,2):unstable(nn,x,R,2,300))
       bad=BAD(aa); if(bad){ lo=prev;hi=aa; int q; for(q=0;q<16;q++){double mid=.5*(lo+hi); if(BAD(mid))hi=mid; else lo=mid;} v[j]=lo; if(j==0){stab(nn,lo,R,2);c1=bC*m/2;k1=bk;} break;} prev=aa; } }
     printf("  %.3f  %9.5f  %9.5f  %.4f   %.4f %.3f\n",rt[i],v[0],v[1],v[1]>0?v[0]/v[1]:-1,c1,k1); fflush(stdout);} } return 0; }
