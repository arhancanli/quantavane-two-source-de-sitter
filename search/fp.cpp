#include <cstdio>
#include <cfloat>
#include <cmath>
int main(){ volatile double a=1+ldexp(1.,-30),b=a,c=-1-ldexp(1.,-29); double x=a,y=b,z=c; double e=x*y+z; volatile double q=1.,t=3.; double w=q/t; printf("FP evalmethod %d fused %s third %.17g sqrt2 %.17g\n",(int)FLT_EVAL_METHOD,e==0?"no":"YES",w,sqrt((double)(volatile double&)(*(new double(2.))))); return !(FLT_EVAL_METHOD==0&&e==0); }
