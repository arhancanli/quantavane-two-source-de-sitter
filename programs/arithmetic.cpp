// Prints operations of first.cpp on random elements in hexadecimal numbers; arithmetic.py compares them with exact rational numbers.
#define main main_first
#include "first.cpp"
#undef main
static unsigned long long SEED=88172645463325252ULL; static double rnd(){ SEED^=SEED<<13; SEED^=SEED>>7; SEED^=SEED<<17; return (double)(SEED>>11)*ldexp(1.0,-53)*2-1; }
static W any(double q,bool one){ W a; a.zero(); for(int i=0;i<=N0;i++) for(int j=0;j<=N1-i;j++) a.c[i][j]=rnd()*pow(q,i+j); if(one) a.c[0][0]=1+0.5*rnd(); for(int i=0;i<=DL;i++) for(int j=0;j<=DL-i;j++) a.e[i][j]=a.c[i][j]*rnd()*ldexp(1.0,-54); a.fin(); return a; }
static void out(const char*t,const W&a){ printf("%s %a",t,a.R); for(int i=0;i<=N0;i++) for(int j=0;j<=N1-i;j++) printf(" %a %a",a.c[i][j],i+j<=DL?a.e[i][j]:0.0); printf("\n"); }
int main(){ for(int n=0;n<24;n++){ double q=n%3==0?1:n%3==1?0.03:1e-4; W a=any(q,true),b=any(q,false),d=any(q,false); out("a",a); out("b",b); out("d",d); out("a*b",a*b); Acc A; A.add(a,b); A.add(b,d); A.add(d,-5.0); out("a*b+b*d-5d",A.get()); out("a+b",a+b); out("a-b",a-b); out("3b",3.0*b); out("b/7",dv(b,7)); out("1/a",q<1?inv(a):W(1.0)); }
  return 0; }
