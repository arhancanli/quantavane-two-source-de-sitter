/* Scalar modes of Gauss-Bonnet-de Sitter holes, K=1, r_h=1, W = psi + a psi^2 - lam. Floating point (illustration, not a proof).
   Zero-energy equation (w u')' = Q u on (r_h, r_c); there is a growing mode iff the solution regular at r_h has a zero before r_c.
   The sign of the Wronskian of the two regular solutions at the middle, with the number of zeros, decides.
   Usage: thresholds_ds   prints a_crit for l=2,3,4 and the explicit bounds. */
#include <stdio.h>
#include <math.h>
static int n; static double a, lam, mu, gam, m, cc, A;
typedef struct {double f,tau,rho,X,H,P,w,Q,fp;} B;
static B bg(double r){ B b; double x=4*a*mu/(A*pow(r,n+1)), s=sqrt(A*(1+x)), psi=2*(lam+mu/pow(r,n+1))/(1+s);
  double T=pow(r,n-1)*s, t=0.5*(n+1)*x/(1+x), p=1/T;
  b.f=1-r*r*psi; b.tau=n-1-t; b.rho=(n*(n-1.)-3*n*t+3*t*t)/b.tau; b.X=cc*p; b.H=m+b.X; b.P=b.tau*p/r;
  b.w=b.f*r*r*b.P/(b.H*b.H); b.Q=b.P/(b.H*b.H)*gam/n*(b.rho-2*b.tau*b.X/b.H); b.fp=(2*b.f+2./n*(b.X-n))/r; return b;}
static void setup(int nn,double aa,double R,int l){ n=nn;a=aa; double Rn=pow(R,n+1);
  lam=(pow(R,n-1)+a*pow(R,n-3)-1-a)/(Rn-1); mu=1+a-lam; A=1+4*a*lam; gam=l*(l+n-1.); m=gam-n; cc=0.5*n*(n+1)*mu; }
static int nodes; 
static void shoot(double r0,double r1,int N,double *u,double *v){ /* regular at r0 */
  double h=(r1-r0)/N; B b=bg(r0); double g=b.P/(b.H*b.H), wp=b.fp*r0*r0*g, s=b.Q/wp, e=h*1e-3;
  double U=1+s*e, V=b.Q*e, r=r0+e; int i; nodes=0; h=(r1-r)/N;
  /* graded steps near r0 */
  int M=N; double q=log((r1-r0)/e)/M; double y0=log(fabs(e));
  for(i=0;i<M;i++){ double k1u,k1v,k2u,k2v,k3u,k3v,k4u,k4v,sg=(r1>r0)?1:-1,ee=fabs(e);
    double qq=log(fabs(r1-r0)/ee)/M, y=log(ee)+i*qq,d; B c; (void)q;(void)y0;
    d=exp(y); c=bg(r0+sg*d); k1u=sg*d*V/c.w; k1v=sg*d*c.Q*U;
    d=exp(y+qq/2); c=bg(r0+sg*d); k2u=sg*d*(V+qq/2*k1v)/c.w; k2v=sg*d*c.Q*(U+qq/2*k1u);
    k3u=sg*d*(V+qq/2*k2v)/c.w; k3v=sg*d*c.Q*(U+qq/2*k2u);
    d=exp(y+qq); c=bg(r0+sg*d); k4u=sg*d*(V+qq*k3v)/c.w; k4v=sg*d*c.Q*(U+qq*k3u);
    double Un=U+qq/6*(k1u+2*k2u+2*k3u+k4u); V+=qq/6*(k1v+2*k2v+2*k3v+k4v); if(Un*U<0)nodes++; U=Un; }
  *u=U;*v=V; }
static int unstable(int nn,double aa,double R,int l,int N){ double u1,v1,u2,v2; int k; setup(nn,aa,R,l); double rm=0.5*(1+R);
  shoot(1,rm,N,&u1,&v1); k=nodes; shoot(R,rm,N,&u2,&v2); k+=nodes; if(k) return 1; /* a zero of either regular solution inside */
  /* no zeros, both positive at rm: negative energy iff v1/u1 < v2/u2 */
  return v1/u1 < v2/u2; }
static double th(int l){ return 0; }
static double tc(int nn,int l){ double g=l*(l+nn-1.),N=nn; /* gam(n(n-1)-3nt+3t^2) = 2n (n-1-t)^2 */
  double c2=3*g-2*N, c1=-3*N*g+4*N*(N-1), c0=g*N*(N-1)-2*N*(N-1)*(N-1), D=c1*c1-4*c2*c0; return D<0?1e9:(-c1-sqrt(D))/(2*c2); }
static double thor(double aa,double R,int nn){ setup(nn,aa,R,2); double x=4*a*mu/A; return 0.5*(n+1)*x/(1+x); }
static double E1(int nn,double aa,double R,int l){ setup(nn,aa,R,l); B h=bg(1),c=bg(R); return h.P/(h.H*h.H)-R*c.P/(c.H*c.H)+(1/c.H-1/h.H)/cc; }
int main(){ double rt[]={0.999,0.98,0.957,0.935,0.912,0.884,0.845,0.792,0.768,0.737,0.7,0.662,0.6,0.5,0.4,0.3,0.2}; int i,nn,l;
  for(nn=3;nn<=8;nn++){ printf("D=%d  t_c=%.6f  extremal a_c=%.6f  in units of Cuyubamba et al. %.4f\n",nn+2,tc(nn,2),tc(nn,2)/(4-2*tc(nn,2)),tc(nn,2)/(4-2*tc(nn,2))*2/((nn-1.)*(nn-2.)));
    printf("  rh/rc   a_stable(bound)  a_crit l=2     l=3       l=4      l=12   a_unstable(u=1)   (l=2 in their units)\n");
    for(i=0;i<17;i++){ double R=1/rt[i],r[5],lo,hi; int ls[4]={2,3,4,12},j,k;
      for(j=0;j<4;j++){ l=ls[j]; r[j]=-1; double prev=0; int found=0; for(k=1;k<=60&&!found;k++){ double aa=0.01*pow(1.2,k); if(unstable(nn,aa,R,l,400)){found=1;lo=prev;hi=aa;} else prev=aa; }
        if(found){ for(k=0;k<36;k++){ double mid=.5*(lo+hi); if(unstable(nn,mid,R,l,400))hi=mid; else lo=mid;} r[j]=hi; } }
      double s=-1; lo=0; { double prev=0; for(k=1;k<=60;k++){ double aa=0.01*pow(1.2,k); if(thor(aa,R,nn)>tc(nn,2)){lo=prev;hi=aa; for(int q=0;q<50;q++){double mid=.5*(lo+hi); if(thor(mid,R,nn)>tc(nn,2))hi=mid; else lo=mid;} s=lo;break;} prev=aa; } }
      double e=-1; { double prev=0; for(k=1;k<=60;k++){ double aa=0.01*pow(1.2,k); if(E1(nn,aa,R,2)<0){lo=prev;hi=aa; for(int q=0;q<50;q++){double mid=.5*(lo+hi); if(E1(nn,mid,R,2)<0)hi=mid; else lo=mid;} e=hi;break;} prev=aa; } }
      printf("  %.3f   %9.5f   %9.5f %9.5f %9.5f %9.5f   %9.5f      %.4f\n",rt[i],s,r[0],r[1],r[2],r[3],e,r[0]*2/((nn-1.)*(nn-2.))); } }
  return 0; }
