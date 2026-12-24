// Growth rate of the spherical mode on the second branch, also where P=-Phi' has a zero (contour in complex z). Floating point.
#include <stdio.h>
#include <math.h>
#include <complex.h>
typedef double D; typedef double complex C;
static void F(const C*y,C*k,D l2){C r=y[0],r1=y[1],H=y[2],H1=y[3],q=y[4],p=y[5],rr=(-q*r/6-H1*r1)/H;k[0]=r1;k[1]=rr;k[2]=H1;k[3]=q-2;k[4]=p;k[5]=6*(r*rr-2*r1*r1);
 C P=6*r*r1-p,ry=r1/P,w=q*q/2-2*q+6*r*r,V=(6*q+36*r*r)/36-12*r*q*ry+36*w*ry*ry;k[6]=y[7];k[7]=(-(H1)*0+ (V-l2/H)*y[6]+H1*y[7])/(-H);}
static void st(C*y,C h,D l2){C a[8],b[8],c[8],d[8],t[8];int i;F(y,a,l2);for(i=0;i<8;i++)t[i]=y[i]+h/2*a[i];F(t,b,l2);for(i=0;i<8;i++)t[i]=y[i]+h/2*b[i];F(t,c,l2);for(i=0;i<8;i++)t[i]=y[i]+h*c[i];F(t,d,l2);for(i=0;i<8;i++)y[i]+=h/6*(a[i]+2*b[i]+2*c[i]+d[i]);}
static void init(D rh,D d,C z,C*y){D r1=(1+d)*rh,q=6*(1+d),p=6*rh*rh*d-(1+d)*(6+18*d),rr=((p*rh+q*r1)/6+(q-2)*r1)/2,q2=6*(rh*rr-2*r1*r1);
 y[0]=rh+r1*z+rr*z*z/2;y[1]=r1+rr*z;y[2]=-z+(q-2)*z*z/2+p*z*z*z/6;y[3]=-1+(q-2)*z+p*z*z/2;y[4]=q+p*z+q2*z*z/2;y[5]=p+q2*z;}
static int side(D rh,D d){C y[8];D z=1e-5;init(rh,d,z,y);y[6]=y[7]=0;for(int n=0;n<400000;n++){D r=creal(y[0]),r1=creal(y[1]),H=creal(y[2]),H1=creal(y[3]),q=creal(y[4]),p=creal(y[5]);D s=r1/(r*r),h=-r*r*H,f=h*s*s,xi=s*(-(2*r1*H/r+H1))*r,B=1-f-xi,Q=q-6*xi;
 if(z>1e-3){if(d>0){if(B>0)return 1;if(Q<0)return -1;}else{if(B<0||r1<0||(H1<0&&q<0&&p<0))return 1;if(Q>0)return -1;}}D a=fabs(H/(fabs(H1)+1e-9)),b=r/(fabs(r1)+1e-9),hh=.01*fmin(a,b);if(hh>.003)hh=.003;st(y,hh,0);z+=hh;}return 0;}
static D endz(D rh,D d,D R){C y[8];D z=1e-5;init(rh,d,z,y);y[6]=y[7]=0;while(creal(y[0])<R){D a=cabs(y[2])/(cabs(y[3])+1e-9),b=creal(y[0])/(cabs(y[1])+1e-9),hh=.004*fmin(a,b);if(hh>.002)hh=.002;st(y,hh,0);z+=hh;}return z;}
static C phi(D rh,D d,D l,D ze,D eta){C y[8],z=1e-5;init(rh,d,z,y);
 D q=6*(1+d),p=6*rh*rh*d-(1+d)*(6+18*d),P=6*rh*rh*(1+d)-p,ry=(1+d)*rh/P,w=q*q/2-2*q+6*rh*rh,V=(6*q+36*rh*rh)/36-12*rh*q*ry+36*w*ry*ry;
 // phi=z^l(1+c z), c from Frobenius with X=z-(q-2)z^2/2
 D X2=-(q-2)/2; D c=(V-l*l*X2-l*(l+1)*X2)/(2*l+1);
 y[6]=1+c*z; y[7]=l/z+(l+1)*c; int n=60000; D t0=pow(1e-5/ze,.25);
 for(int i=0;i<n;i++){D t=t0+(1-t0)*i/n,t1=t0+(1-t0)*(i+1)/n;D u=1-pow(1-pow(t,4),2.),u1=1-pow(1-pow(t1,4),2.);
  C za=ze*u*(1+I*eta*(1-u)*(1-u)),zb=ze*u1*(1+I*eta*(1-u1)*(1-u1));if(i==0)za=z; st(y,zb-za,l*l);} return y[6];}
int main(){D rs[]={.7,.6,.57,.55,.54,.535,.53,.52,.5,.4};
 for(int c=0;c<10;c++){D rh=rs[c],a=-.98,b=-.2;int sa=side(rh,a);for(int i=0;i<46;i++){D m=(a+b)/2;if(side(rh,m)==sa)a=m;else b=m;}D d=(a+b)/2,ze=endz(rh,d,rh+5.);
  printf("rh=%.3f d=%.6f P0/6=%.4f gauge:",rh,d,rh*rh+(1+d)*(1+3*d)); D pr=0;D lam=-1;
  for(int i=0;i<=24;i++){D l=.002+.25*i*(1+i/12.);C v=phi(rh,d,l,ze,.6);if(i<2||i==24)printf(" g(%.2f)=%.2g%+.1gi",l,creal(v),cimag(v));if(i&&pr*creal(v)<0){D la=.002+.25*(i-1)*(1+(i-1)/12.),lb=l;for(int k=0;k<22;k++){D m=(la+lb)/2;if(creal(phi(rh,d,m,ze,.6))*pr>0)la=m;else lb=m;}lam=la;printf(" lambda=%.5f",lam);}pr=creal(v);}
  puts("");}
}
