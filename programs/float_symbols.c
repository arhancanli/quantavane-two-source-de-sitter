// usage: float_symbols check L | G L p12 p13 p14 p15 p23 p24 p25 p34 p35 p45   (L<=40).  NUMERICAL, floating point, proves nothing. Lorentzian 10j symbols, spherical harmonics centred at node o, outer node u. Z = (2pi^2)^4 T * product of all ten labels.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <unistd.h>
#include <time.h>
#define LM 41
#define ND 110
#define NT 90
#define PI M_PI
static int L=20; static double hd=.15,hs=.18; static int Nd=60,Ns=46;
static double gx[NT],gw[NT]; 
static void gl(int n,double*x,double*w){for(int i=0;i<n;i++){double z=cos(PI*(i+.75)/(n+.5)),p1,p2,pp;for(int it=0;it<50;it++){p1=1;p2=0;for(int j=0;j<n;j++){double p3=p2;p2=p1;p1=((2*j+1)*z*p2-j*p3)/(j+1);}pp=n*(z*p1-p2)/(z*z-1);double dz=p1/pp;z-=dz;if(fabs(dz)<1e-15)break;}x[i]=z;w[i]=2/((1-z*z)*pp*pp);}}
typedef double F[LM][ND];
static void rad(double c,double h,int N,F f){ // f[l][k], d=(k+1)h
 double complex ph[LM];ph[0]=1;for(int l=1;l<=L;l++)ph[l]=ph[l-1]*(l-I*c)/cabs(l-I*c);
 for(int k=0;k<N;k++){double d=(k+1)*h,sh=sinh(d),ch=cosh(d);double re[NT],im[NT],t[NT],a[NT],b[NT];
  for(int i=0;i<NT;i++){double u=d*gx[i];t[i]=(ch-exp(u))/sh;double g=d/(2*sh)*gw[i];re[i]=g*cos(c*u);im[i]=-g*sin(c*u);a[i]=1;b[i]=t[i];}
  for(int l=0;l<=L;l++){double r=0,s=0;for(int i=0;i<NT;i++){r+=re[i]*a[i];s+=im[i]*a[i];}
   f[l][k]=creal(ph[l])*r-cimag(ph[l])*s;double c1=(2*l+3.)/(l+2),c2=(l+1.)/(l+2);for(int i=0;i<NT;i++){double n=c1*t[i]*b[i]-c2*a[i];a[i]=b[i];b[i]=n;}}}}
static double *Gam[LM]; // Gam[m][q][l][l']
#define IX(q,l,k) (((q)*LM+(l))*LM+(k))
static void gaunt(void){int n=2*L+2;double x[200],w[200];gl(n,x,w);static double Y[LM][LM][200],P[LM][200];
 for(int i=0;i<n;i++){P[0][i]=1;P[1][i]=x[i];for(int l=2;l<=L;l++)P[l][i]=((2*l-1)*x[i]*P[l-1][i]-(l-1)*P[l-2][i])/l;
  double pmm=sqrt(1/(4*PI));for(int m=0;m<=L;m++){if(m)pmm*=sqrt(1-x[i]*x[i])*sqrt((2*m+1.)/(2*m));Y[m][m][i]=pmm;if(m<L)Y[m][m+1][i]=sqrt(2*m+3.)*x[i]*pmm;
   for(int l=m+2;l<=L;l++)Y[m][l][i]=sqrt((4.*l*l-1)/(l*l-m*m))*(x[i]*Y[m][l-1][i]-sqrt(((l-1.)*(l-1)-m*m)/(4.*(l-1)*(l-1)-1))*Y[m][l-2][i]);}}
 for(int m=0;m<=L;m++){Gam[m]=calloc(LM*LM*LM,8);for(int l=m;l<=L;l++)for(int k=l;k<=L;k++){double yy[200];for(int i=0;i<n;i++)yy[i]=8*PI*PI*w[i]*Y[m][l][i]*Y[m][k][i];
   for(int q=k-l;q<=L&&q<=k+l;q+=2){double s=0;for(int i=0;i<n;i++)s+=yy[i]*P[q][i];Gam[m][IX(q,l,k)]=Gam[m][IX(q,k,l)]=s;}}}}
// labels p[5][5]; returns T' = (2pi^2)^4 T
static double G[ND];
static double Tp(double p[5][5],int o,int u){int n[3],c=0;for(int i=0;i<5;i++)if(i!=o&&i!=u)n[c++]=i;
 static F fb[3],fs[3],fc[3];double pab[3]={p[n[0]][n[1]],p[n[1]][n[2]],p[n[2]][n[0]]};
 for(int j=0;j<3;j++){rad(p[u][n[j]],hd,Nd,fb[j]);rad(p[u][n[j]],hs,Ns,fs[j]);rad(pab[j],hd,Nd,fc[j]);}
 // node j: left edge pab[(j+2)%3], right edge pab[j]
 static double J[3][LM*LM*LM];
 for(int j=0;j<3;j++){double a=p[o][n[j]];F*A=&fc[(j+2)%3],*B=&fc[j];static double w[ND];for(int k=0;k<Nd;k++){double d=(k+1)*hd;w[k]=hd*sinh(d)*sin(a*d)/a;}
  for(int l=0;l<=L;l++)for(int r=0;r<=L;r++){double v[ND];for(int k=0;k<Nd;k++)v[k]=w[k]*(*A)[l][k]*(*B)[r][k];
   for(int q=abs(l-r);q<=L&&q<=l+r;q+=2){double s=0;for(int k=0;k<Nd;k++)s+=v[k]*fb[j][q][k];J[j][IX(q,l,r)]=s*(2*q+1);}}}
 double tot=0;
 for(int i=0;i<Ns;i++){double s=(i+1)*hs,g=0;for(int m=0;m<=L;m++){double M[3][LM][LM];int z=L+1-m;
   for(int j=0;j<3;j++)for(int l=m;l<=L;l++)for(int r=m;r<=L;r++){double t=0;double*Jp=J[j],*Gp=Gam[m];for(int q=abs(l-r);q<=L&&q<=l+r;q+=2)t+=fs[j][q][i]*Jp[IX(q,l,r)]*Gp[IX(q,l,r)];M[j][l-m][r-m]=t;}
   double t=0;for(int a=0;a<z;a++)for(int b=0;b<z;b++){double v=0;for(int e=0;e<z;e++)v+=M[0][a][e]*M[1][e][b];t+=v*M[2][b][a];}
   t*=(m?2:1);g+=t;if(m>3&&fabs(t)<1e-10*fabs(g))break;}
  G[i]=g;tot+=hs*sinh(s)*sin(p[o][u]*s)/p[o][u]*g;}
 return 4*PI*tot;}
static void set(double p[5][5],const double*v){int c=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)p[i][j]=p[j][i]=v[c++];} // 12 13 14 15 23 24 25 34 35 45
static double Zof(const double*v,int o,int u){double p[5][5]={{0}};set(p,v);double t=Tp(p,o,u);for(int i=0;i<10;i++)t*=v[i];return t;}
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
int main(int c,char**v){if(getenv("SHORT"))alarm(2);double t0=now();gl(NT,gx,gw);if(c>2)L=atoi(v[2]);gaunt();double N4=pow(2*PI*PI,4);
 if(!strcmp(v[1],"check")){double S[][10]={{1,1,1,1,1,1,1,1,1,1},{2,2,2,2,2,2,2,2,2,2},{.5,6,3.5,3.5,.5,.5,.5,3.5,3.5,6},{1,7,4,4,1,1,1,4,4,7},{4.5,6.8,6.8,6.8,2,2,2,2.5,2.5,2.5}};
  for(int i=0;i<5;i++){double pr=1;for(int j=0;j<10;j++)pr*=S[i][j];for(int k=0;k<3;k++){int o=k==0?0:k==1?1:2,u=k==0?1:k==1?0:0;double z=Zof(S[i],o,u);printf("set %d centre %d outer %d: T=%.4e Z=%.4f  (%.2f s)\n",i,o+1,u+1,z/pr/N4,z,now()-t0);}}}
 if(!strcmp(v[1],"fam")){ // family [beta; A,B,B; beta^3; B,B,A] : args L then triples
  for(int i=3;i+2<c;i+=3){double b=atof(v[i]),A=atof(v[i+1]),B=atof(v[i+2]);double w[10]={b,A,B,B,b,b,b,B,B,A};printf("beta=%g A=%g B=%g Z=%.4f %.4f (%.2f s)\n",b,A,B,Zof(w,0,1),Zof(w,2,0),now()-t0);}}
 if(!strcmp(v[1],"gen")){for(int i=3;i+9<c;i+=10){double w[10];for(int j=0;j<10;j++)w[j]=atof(v[i+j]);printf("Z=%.4f %.4f %.4f (%.2f s)\n",Zof(w,0,1),Zof(w,2,0),Zof(w,1,0),now()-t0);}}
 if(!strcmp(v[1],"G")){hs=.2;Ns=40;double w[10];for(int j=0;j<10;j++)w[j]=atof(v[3+j]);double z=Zof(w,0,2);for(int i=0;i<30;i++)printf("r=%.1f G=%.6e\n",(i+1)*hs,G[i]);printf("Z=%.4f\n",z);double pr=1;for(int j=0;j<10;j++)pr*=w[j];printf("RESULT floating point, centre x_1, no error bound: (2 pi^2)^4 T = %.4e\n",z/pr);}
 if(!strcmp(v[1],"opt")){ // opt L seed step start(10): random descent of min over nothing, strict labels only
  srand48(atoi(v[3]));double st=atof(v[4]),w[10],best;for(int j=0;j<10;j++)w[j]=atof(v[5+j]);best=Zof(w,0,1);int n=0;
  while(now()-t0<1.75){double x[10],p[5][5]={{0}};int ok=1;for(int j=0;j<10;j++)x[j]=fmin(14,fmax(.3,w[j]+(drand48()<.4?st*(2*drand48()-1):0)));set(p,x);
   for(int i=0;i<5;i++){double S=0,mx=0;for(int j=0;j<5;j++){S+=p[i][j];if(p[i][j]>mx)mx=p[i][j];}if(2*mx>S-.1)ok=0;}if(!ok)continue;
   double z=Zof(x,0,1);n++;if(z<best){double z2=Zof(x,2,0);if(z2<best*.8){best=z;memcpy(w,x,80);}}}
  printf("n=%d best=%.3f  other centre %.3f %.3f:",n,best,Zof(w,2,0),Zof(w,3,4));for(int j=0;j<10;j++)printf(" %.2f",w[j]);puts("");}
 return 0;}
