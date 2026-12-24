/* Coupled scalar system of charged Gauss-Bonnet holes (Takahashi, arXiv:1209.2867, (71), (72)), K=1, r_h=1, W=psi+a psi^2-lam.
   Zero-energy matrix solution regular at r_h; zeros of its determinant outside = number of growing modes. Floating point.
   Controls: a=1e-6 must agree with the decoupled Kodama-Ishibashi potentials; lam>0, D=7 near extremality must be unstable. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int n; static double a,lam,M,Q2,m,g,e;
typedef struct{double f,fp,fpp,T,T1,T2,H,H1,J,X;} B;
static B bg(double r){ B b; double u=M*pow(r,-n-1.),q=Q2*pow(r,-2.*n),Y=1+4*a*(lam+u-q),Y1=4*a*(-(n+1)*u+2*n*q)/r,Y2=4*a*((n+1.)*(n+2)*u-2.*n*(2*n+1)*q)/(r*r);
  double S=sqrt(Y),S1=Y1/(2*S),S2=Y2/(2*S)-Y1*Y1/(4*S*S*S),R=pow(r,n-1.),ps=2*(lam+u-q)/(1+S),p1=S1/(2*a),p2=S2/(2*a);
  b.f=1-r*r*ps; b.fp=-2*r*ps-r*r*p1; b.fpp=-2*ps-4*r*p1-r*r*p2; b.T=R*S; b.T1=R*((n-1)*S/r+S1); b.T2=R*((n-1.)*(n-2)*S/(r*r)+2*(n-1)*S1/r+S2);
  b.H=m+n/2.*(r*b.fp-2*b.f+2); b.H1=n/2.*(r*b.fpp-b.fp); b.X=b.H-m; b.J=2-b.T*b.T2/(b.T1*b.T1); return b; }
/* fields u=h Psi, v=r^{(n-2)/2} zeta : energy int f r^2 G u'^2 + Ug u^2 + f r^{2-n} v'^2 + Uem v^2 + 2 Uc u v, G=T'/(HT)^2 */
static void coef(double r,double*wu,double*wv,double*Ug,double*Uc,double*Ue){ B b=bg(r); double G=b.T1/pow(b.H*b.T,2),L=2*(b.H1/b.H+b.T1/b.T),rn=pow(r,-(double)n);
  double fl=b.fp+b.f*(b.T2/b.T1-(n-2)/r-L), fk=-b.fp+b.f*((2*n-2)/r+L); /* f (ln fT'/(r^{n-2}(AT)^2))', f (ln r^{2n-2}(AT)^2/f)' */
  *wu=b.f*r*r*G; *wv=b.f*r*r*rn; *Ug=r*r*G*(g/(n*r)*(2*m*b.T1/(b.H*b.T)-b.T2/b.T1)+n*e*e*rn/(b.H*b.T)*fl);
  *Ue=r*r*rn*(g/(r*r)*(1+2*e*e*r*rn/(b.H*b.T))+n*e*e*rn/(b.H*b.T)*fk);
  *Uc=sqrt(m/n)*sqrt(b.T1)*pow(r,-n/2.)/(2*b.H)*(-4*g*e/(r*b.T)+2*n*e/b.T*fl)*(r*sqrt(b.T1)/(b.H*b.T))*pow(r,-(n-2)/2.); }
static void rhs(double r,const double*y,double*d,double s){ double wu,wv,Ug,Uc,Ue; int i; coef(r,&wu,&wv,&Ug,&Uc,&Ue); for(i=0;i<2;i++){const double*z=y+4*i;double*k=d+4*i; k[0]=s*z[2]/wu;k[1]=s*z[3]/wv;k[2]=s*(Ug*z[0]+Uc*z[1]);k[3]=s*(Uc*z[0]+Ue*z[1]);} }
static int zeros(double rmax,int N){ double x0=1e-6,y[8]={1,0,0,0,0,1,0,0},wu,wv,Ug,Uc,Ue; int i,j,c=0; coef(1+x0,&wu,&wv,&Ug,&Uc,&Ue); y[2]=Ug*x0;y[3]=Uc*x0;y[6]=Uc*x0;y[7]=Ue*x0;
  double q=log((rmax-1)/x0)/N,dt=1; for(i=0;i<N;i++){ double x=x0*exp(i*q),k[4][8],t[8]; double xm=x*exp(q/2),x1=x*exp(q); rhs(1+x,y,k[0],x*q); for(j=0;j<8;j++)t[j]=y[j]+k[0][j]/2; rhs(1+xm,t,k[1],xm*q); for(j=0;j<8;j++)t[j]=y[j]+k[1][j]/2; rhs(1+xm,t,k[2],xm*q); for(j=0;j<8;j++)t[j]=y[j]+k[2][j]; rhs(1+x1,t,k[3],x1*q);
    double mx=0; for(j=0;j<8;j++){y[j]+=(k[0][j]+2*k[1][j]+2*k[2][j]+k[3][j])/6; if(fabs(y[j])>mx)mx=fabs(y[j]);} double nd=y[0]*y[5]-y[1]*y[4]; if(nd*dt<0)c++; if(nd!=0)dt=nd; if(mx>1e100)for(j=0;j<8;j++)y[j]*=1e-100; if(!(mx<1e300))return -99; } return c; }
static int make(int nn,double aa,double la,double q2,int l){ n=nn;a=aa;lam=la;Q2=q2;M=1+a-la+q2;g=l*(l+n-1.);m=g-n;e=sqrt(n*(n-1.)*Q2); return bg(1).fp>0; }
static double q2ext(int nn,double aa,double la){ return ((nn-1)+(nn-3)*aa-(nn+1)*la)/(nn-1); }
static double U(void){return rand()/(double)RAND_MAX;}
int main(){ int i,k; /* control 1: near-extremal D=7 de Sitter (Einstein), lam chosen */
  double lam0=0.2; for(k=0;k<3;k++){ double q=q2ext(5,1e-6,lam0)*(k==0?0.999:k==1?0.9:0.3); make(5,1e-6,lam0,q,2); double rc=1.0001; while(bg(rc).f>0)rc+=1e-4; printf("control Einstein D=7 lam=0.2 Q2/Q2ext=%.3f r_c=%.4f growing l=2: %d\n",q/q2ext(5,1e-6,lam0),rc,zeros(rc-1e-7,4000)); }
  int tot=0,conv=0,bad=0,nc=0,ncu=0,nan_=0; srand(11);
  for(i=0;i<6000;i++){ int nn=3+rand()%7; double aa=exp(-5+7*U()), la=(i%2)?0:-exp(-3+5*U()); if(1+4*aa*la<=0)continue; double qm=q2ext(nn,aa,la),q=qm*(1-pow(U(),3)); int l=2+(rand()%3); if(!make(nn,aa,la,q,l))continue; tot++;
    int cv=1,j; for(j=0;j<=200;j++){ double r=exp(4.*j/200); B b=bg(r); if(b.f<-1e-9||b.T1<=0||!(b.T==b.T)){cv=-1;break;} if(b.T2<0||b.J<0){cv=0;} } if(cv<0)continue; if(cv)conv++; else {nc++;}
    int z=zeros(la==0?1e3:60,1500); if(z==-99){nan_++;continue;} if(cv&&z>0){bad++; if(bad<=8)printf("growing though T,1/T convex: D=%d a=%.4g lam=%.4g Q2/Qext=%.4f l=%d zeros=%d\n",nn+2,aa,la,q/qm,l,z);} if(!cv&&z>0)ncu++; }
  printf("Lambda<=0: holes %d, both convex %d, growing l=2..4 among these %d; not convex %d, growing %d; failed runs %d\n",tot,conv,bad,nc,ncu,nan_); return 0; }
