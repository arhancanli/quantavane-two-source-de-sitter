/* Coupled scalar system (72) of 1209.2867 on general Lovelock-Maxwell backgrounds, K=1, r_h=1, Lambda<=0. The theory is given by the profile J(r)=p p''/p'^2 in [0,2]
   (piecewise constant), tau(1), the charge b=n^2 Q^2 p(1) and X(1)>=n:  r tau'=tau(1+tau-J tau), r(ln p)'=-tau, X=(X_h+b-b r^{1-n})p/p_h, y=(n-1)b r^{1-n}p/p_h, r f'=2f-2+(2/n)X.
   Fields u=h Psi, v: energy int f r^2 P/H^2 u'^2+Ug u^2+n m r^{2-n}(f v'^2+Ue v^2)+2 Uc u v.  Counts zeros of the determinant of the regular 2x2 solution. b=0 is the control (theorem). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int n; static double m,g,b,Xh,Js[64]; static int NJ=24; static double L; /* ln r_max */
static double U(void){return rand()/(double)RAND_MAX;}
static double Jof(double x){ double z=x/3.0; int i=(int)(z*NJ); return i<NJ?Js[i]:n/(n-1.); }
typedef struct{double tau,lp,f;} S;
/* x=ln r ; f is stored */
static void bg(double x,S s,double J,double*c,double*ds){ double r1=exp((1-n)*x),p=exp(s.lp),X=(Xh+b-b*r1)*p,y=(n-1)*b*r1*p,H=m+X,rho=J*s.tau,f=s.f,rf1=2*f-2+2./n*X,hh=(-s.tau*X+y)/H; double q=f*(rho+n-2+2*hh);
  double rP=s.tau*p; /* rP */ /* all energy densities per dx (dr=r dx): int [ku u_x^2+Ag u^2+kv v_x^2+Ae v^2+2 Ac u v]dx ; p(1)=1 fixes the unit of T: eps^2=b(n-1)/n */
  double e=sqrt(b*(n-1.)/n); c[0]=f*rP/(H*H); /* f r^2 P/H^2 u_r^2 dr = f rP/H^2 u_x^2 dx */ c[1]=n*m*f*r1; c[2]=rP/(H*H)*(g/n*(rho-2*s.tau*X/H)+y/H*(rf1-q)); 
  c[3]=n*m*r1*(g*(1+2*y/(n*H))+y/H*(-rf1+f*(2*n-2+2*hh+2*s.tau))); c[4]=m*e*r1*rP/(H*H)*(-2*g+n*rf1-n*q);
  ds[0]=s.tau*(1+s.tau-J*s.tau); ds[1]=-s.tau; ds[2]=rf1; }
static int count(double tauh,int N,double*finf,int*bad){ S s={tauh,0,0}; double y[8]={1,0,0,0,0,1,0,0},x=0,h; int i,j,k,z=0; double od=1; *bad=0; double x0=1e-5; double c[5],ds[3]; bg(0,s,Jof(0),c,ds); s.f=ds[2]*x0; s.tau+=ds[0]*x0; s.lp-=tauh*x0; y[2]=c[2]*x0;y[3]=c[4]*x0;y[6]=c[4]*x0;y[7]=c[3]*x0; x=x0;
  for(i=0;i<N;i++){ /* log steps near the horizon, then uniform */ double nx; if(i<N/4) nx=x0*pow(0.02/x0,(i+1.)/(N/4)); else nx=0.02+(L-0.02)*(i+1.-N/4)/(N-N/4); h=nx-x; double J=Jof(x+0.5*h),K[4][11],st[4]={0,.5,.5,1};
    for(k=0;k<4;k++){ S t=s; double w[8]; for(j=0;j<8;j++)w[j]=y[j]+(k?st[k]*h*K[k-1][j]:0); if(k){t.tau+=st[k]*h*K[k-1][8];t.lp+=st[k]*h*K[k-1][9];t.f+=st[k]*h*K[k-1][10];} bg(x+st[k]*h,t,J,c,ds); for(j=0;j<2;j++){double*q=w+4*j;K[k][4*j]=q[2]/c[0];K[k][4*j+1]=q[3]/c[1];K[k][4*j+2]=c[2]*q[0]+c[4]*q[1];K[k][4*j+3]=c[4]*q[0]+c[3]*q[1];} K[k][8]=ds[0];K[k][9]=ds[1];K[k][10]=ds[2]; }
    double mx=0; for(j=0;j<8;j++){y[j]+=h/6*(K[0][j]+2*K[1][j]+2*K[2][j]+K[3][j]);if(fabs(y[j])>mx)mx=fabs(y[j]);} s.tau+=h/6*(K[0][8]+2*K[1][8]+2*K[2][8]+K[3][8]); s.lp+=h/6*(K[0][9]+2*K[1][9]+2*K[2][9]+K[3][9]); s.f+=h/6*(K[0][10]+2*K[1][10]+2*K[2][10]+K[3][10]); x=nx;
    if(!(s.f>0)||!(s.tau<200)||!(mx<1e290)){*bad=1;return 0;} double D=y[0]*y[5]-y[1]*y[4]; if(D*od<0)z++; if(D!=0)od=D; if(mx>1e60)for(j=0;j<8;j++)y[j]*=1e-60; }
  *finf=s.f*exp(-2*x); return z; }
int main(int argc,char**argv){ int pass; L=5; for(pass=0;pass<3;pass++){ int k,t=0,gr=0,sh=0; srand(5+pass); double worst=0; for(k=0;k<(pass==2?6000:2500);k++){ int i,bad; double fi; n=5+rand()%5; int l=2+rand()%2; g=l*(l+n-1.); m=g-n; double tauh=exp(-1.5+3.5*U());
      double jm=U()<0.5?0.3:2; for(i=0;i<NJ;i++)Js[i]=jm*U(); Xh=n*(1+pow(U(),3)*4+1e-6); b=pass==0?0:Xh*exp(-3+7*U()); int z=count(tauh,1000,&fi,&bad); if(bad)continue; t++; if(z){gr++; if(pass&&sh<6){sh++; printf("  grows: D=%d l=%d tau_h=%.3f X_h/n=%.4f b/X_h=%.3f J first=%.2f %.2f %.2f %.2f f/r^2 end=%.3g zeros=%d\n",n+2,l,tauh,Xh/n,b/Xh,Js[0],Js[1],Js[2],Js[3],fi,z);} } }
    printf("%s: holes with f>0 out to r=e^5: %d, with a growing mode: %d\n",pass==0?"control, no charge":"charged",t,gr); } return 0; }
