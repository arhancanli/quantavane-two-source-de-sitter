/* Largest r_h/r_c for which no coupling a>0 gives a growing l=2 mode (K=1, Gauss-Bonnet-de Sitter); floating point. Scan of a from 0.05 to 10^7. */
#define main main_old
#include "thresholds_ds.c"
#undef main
static int any(int nn,double q,double*aw){ int k; for(k=0;k<=80;k++){ double aa=0.05*pow(10,8.3*k/80); if(unstable(nn,aa,1/q,2,150)){*aw=aa;return 1;} } return 0; }
int main(){ int nn,i; for(nn=4;nn<=12;nn++){ double lo=.05,hi=.99,aw=0,b=0; for(i=0;i<13;i++){ double q=.5*(lo+hi); if(any(nn,q,&aw)){hi=q;b=aw;}else lo=q;} printf("D=%d  no growing l=2 mode for any a if rh/rc < %.4f  (first unstable a just above: %.3g)\n",nn+2,lo,b);} return 0; }
