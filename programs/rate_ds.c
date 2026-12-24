/* Growth rate sigma/kappa_h of the l-mode near the Nariai limit against sqrt(9/4 - gamma J0/n) - 1/2. Floating point. */
#define main main_old
#include "thresholds_ds.c"
#undef main
static double sg; static int nod;
static void sh(double r0,double r1,int N,double*u,double*v){ double e=(r1-r0)*1e-7,D=fabs(r1-r0),s=(r1>r0)?1:-1; B b=bg(r0); double fp=fabs(b.fp),al=sg/fp,ee=fabs(e),q=log(D/ee)/N; int i;
  b=bg(r0+e); double U=1,V=s*b.w*al/ee; nod=0; (void)0;
  for(i=0;i<N;i++){ double y=log(ee)+i*q,d,k[4][2],uu=U,vv=V; int j; double st[4]={0,.5,.5,1}; for(j=0;j<4;j++){ if(j){uu=U+st[j]*q*k[j-1][0];vv=V+st[j]*q*k[j-1][1];} d=exp(y+st[j]*q); B c=bg(r0+s*d); double r=r0+s*d,g=c.P/(c.H*c.H);
      k[j][0]=s*d*vv/c.w; k[j][1]=s*d*(c.Q+sg*sg*r*r*g/c.f)*uu; }
    double Un=U+q/6*(k[0][0]+2*k[1][0]+2*k[2][0]+k[3][0]); V+=q/6*(k[0][1]+2*k[1][1]+2*k[2][1]+k[3][1]); if(Un*U<0)nod++; U=Un; }
  *u=U;*v=V; }
static int below(double R,double s){ double u1,v1,u2,v2,rm=.5*(1+R); int k; sg=s; sh(1,rm,4000,&u1,&v1); k=nod; sh(R,rm,4000,&u2,&v2); k+=nod; return k||v1/u1<v2/u2; }
int main(){ struct{int n;double a;int l;} c[]={{3,.4,2},{3,1.,2},{3,1.,3},{4,.8,2},{4,3.,3},{5,2.,2},{6,5.,2},{8,8.,2},{4,.3,2}}; double Rs[]={1.03,1.003,1.0003}; int i,j,q;
  printf(" D  a     l  J0       limit    sigma/kappa_h at r_c/r_h = 1.03, 1.003, 1.0003\n");
  for(i=0;i<9;i++){ int nn=c[i].n; double t=4*c[i].a/(1+2*c[i].a),J=(nn*(nn-1.)-3*nn*t+3*t*t)/((nn-1-t)*(nn-1-t)),g=c[i].l*(c[i].l+nn-1.),z=2.25-g*J/nn; printf(" %d %5.2f  %d %8.5f %9.6f ",nn+2,c[i].a,c[i].l,J,z>.25?sqrt(z)-.5:-1);
    for(j=0;j<3;j++){ setup(nn,c[i].a,Rs[j],c[i].l); double kap=.5*bg(1).fp,lo=1e-6*kap,hi=5*kap; if(!below(Rs[j],lo)){printf("   none   ");continue;} for(q=0;q<45;q++){double m1=.5*(lo+hi); if(below(Rs[j],m1))lo=m1; else hi=m1;} printf(" %9.6f",lo/kap);} printf("\n"); } return 0; }
