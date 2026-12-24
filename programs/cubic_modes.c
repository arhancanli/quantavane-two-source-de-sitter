/* Growing l=2 modes of the coupled system (72) on charged holes of W=psi+b2 psi^2+b3 psi^3, K=1, r_h=1, Lambda=0 (coefficient functions typed as in charged_modes.c, from T', T'' of the exact background).
   Usage: prints the number of zeros of the determinant (= number of growing modes) for Q^2 = Q^2_ext (1 - x). */
#define main main_old
#define bg bg_old
#include "charged_modes.c"
#undef bg
#undef main
static double c2,c3; 
static B bgc(double r){ B b; double rhs=M*pow(r,-n-1.)-Q2*pow(r,-2.*n),s=rhs>1?1:rhs,A,A1,p1,p2,w1,w2; int i; for(i=0;i<60;i++){ w1=1+2*c2*s+3*c3*s*s; double ds=(s+c2*s*s+c3*s*s*s-rhs)/w1; s-=ds; if(fabs(ds)<1e-16*fabs(s))break; } w1=1+2*c2*s+3*c3*s*s; w2=2*c2+6*c3*s;
  A=-(n+1)*M*pow(r,-n-2.)+2*n*Q2*pow(r,-2.*n-1); A1=(n+1.)*(n+2)*M*pow(r,-n-3.)-2.*n*(2*n+1)*Q2*pow(r,-2.*n-2); p1=A/w1; p2=(A1-w2*p1*p1)/w1; double R=pow(r,n-1.);
  b.f=1-r*r*s; b.fp=-2*r*s-r*r*p1; b.fpp=-2*s-4*r*p1-r*r*p2; b.T=R*w1; b.T1=R*((n-1)*w1/r+w2*p1); b.T2=R*((n-1.)*(n-2)*w1/(r*r)+2*(n-1)*w2*p1/r+6*c3*p1*p1+w2*p2); b.H=m+n/2.*(r*b.fp-2*b.f+2); b.H1=n/2.*(r*b.fpp-b.fp); b.X=b.H-m; b.J=2-b.T*b.T2/(b.T1*b.T1); return b; }
#define bg bgc
#define coef coef2
#define rhs rhs2
#define zeros zeros2
static void coef(double r,double*wu,double*wv,double*Ug,double*Uc,double*Ue){ B b=bg(r); double G=b.T1/pow(b.H*b.T,2),L=2*(b.H1/b.H+b.T1/b.T),rn=pow(r,-(double)n);
  double fl=b.fp+b.f*(b.T2/b.T1-(n-2)/r-L), fk=-b.fp+b.f*((2*n-2)/r+L);
  *wu=b.f*r*r*G; *wv=b.f*r*r*rn; *Ug=r*r*G*(g/(n*r)*(2*m*b.T1/(b.H*b.T)-b.T2/b.T1)+n*e*e*rn/(b.H*b.T)*fl); *Ue=r*r*rn*(g/(r*r)*(1+2*e*e*r*rn/(b.H*b.T))+n*e*e*rn/(b.H*b.T)*fk);
  *Uc=sqrt(m/n)*sqrt(b.T1)*pow(r,-n/2.)/(2*b.H)*(-4*g*e/(r*b.T)+2*n*e/b.T*fl)*(r*sqrt(b.T1)/(b.H*b.T))*pow(r,-(n-2)/2.); }
static void rhs(double r,const double*y,double*d,double s){ double wu,wv,Ug,Uc,Ue; int i; coef(r,&wu,&wv,&Ug,&Uc,&Ue); for(i=0;i<2;i++){const double*z=y+4*i;double*k=d+4*i; k[0]=s*z[2]/wu;k[1]=s*z[3]/wv;k[2]=s*(Ug*z[0]+Uc*z[1]);k[3]=s*(Uc*z[0]+Ue*z[1]);} }
static int zeros(double rmax,int N){ double x0=1e-9,y[8]={1,0,0,0,0,1,0,0},wu,wv,Ug,Uc,Ue; int i,j,c=0; coef(1+x0,&wu,&wv,&Ug,&Uc,&Ue); y[2]=Ug*x0;y[3]=Uc*x0;y[6]=Uc*x0;y[7]=Ue*x0;
  double q=log((rmax-1)/x0)/N,dt=1; for(i=0;i<N;i++){ double x=x0*exp(i*q),k[4][8],t[8],xm=x*exp(q/2),x1=x*exp(q); rhs(1+x,y,k[0],x*q); for(j=0;j<8;j++)t[j]=y[j]+k[0][j]/2; rhs(1+xm,t,k[1],xm*q); for(j=0;j<8;j++)t[j]=y[j]+k[1][j]/2; rhs(1+xm,t,k[2],xm*q); for(j=0;j<8;j++)t[j]=y[j]+k[2][j]; rhs(1+x1,t,k[3],x1*q);
    double mx=0; for(j=0;j<8;j++){y[j]+=(k[0][j]+2*k[1][j]+2*k[2][j]+k[3][j])/6; if(fabs(y[j])>mx)mx=fabs(y[j]);} double nd=y[0]*y[5]-y[1]*y[4]; if(nd*dt<0)c++; if(nd!=0)dt=nd; if(mx>1e60)for(j=0;j<8;j++)y[j]*=1e-60; if(!(mx<1e200))return -99; } return c; }
int main(){ double xs[]={1e-5,1e-4,1e-3,3e-3,.01,.02,.03,.05,.1,.2,.4,.9}; double T[3][2]={{.7,-.5},{.7,0},{0,0}}; int i,j,l; n=5; for(j=0;j<3;j++){ c2=T[j][0];c3=T[j][1]; double w0=1+c2+c3,w=1+2*c2+3*c3,qe=(6*w0-2*w)/4; for(l=2;l<=3;l++){ g=l*(l+4.);m=g-5; printf("b2=%.2f b3=%.2f l=%d: ",c2,c3,l);
   for(i=0;i<12;i++){ Q2=qe*(1-xs[i]); M=w0+Q2; e=sqrt(20*Q2); double jm=9,jM=-9,tm=9; int k; for(k=0;k<=300;k++){ B b=bgc(1+pow(10,-4+6.*k/300)); if(b.J<jm)jm=b.J; if(b.J>jM)jM=b.J; if(b.T1*1.<0)tm=-1; } printf(" %g:%d%s",xs[i],zeros(500,4000),(jm>=0&&jM<=2&&tm>0)?"c":"n"); } printf("\n"); } }
  printf("number after ':' = growing modes at 1-Q^2/Q^2_ext; c = T and 1/T convex outside, n = not\n"); return 0; }
