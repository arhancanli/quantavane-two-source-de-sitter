/* e[j] = sum_i v[j*ni+i] * ya[a[j]*ni+i] * ya[b[j]*ni+i]  for the pairs j=0..n-1.  Any order of summation is allowed: the rounding bound in equal_large.py does not depend on it. */
void proj(int n,int ni,const double*v,const int*a,const int*b,const double*y,double*e){
  for(int j=0;j<n;j++){ const double*p=v+(long)j*ni,*q=y+(long)a[j]*ni,*r=y+(long)b[j]*ni; double s0=0,s1=0,s2=0,s3=0; int i=0;
    for(;i+4<=ni;i+=4){ s0+=p[i]*q[i]*r[i]; s1+=p[i+1]*q[i+1]*r[i+1]; s2+=p[i+2]*q[i+2]*r[i+2]; s3+=p[i+3]*q[i+3]*r[i+3]; }
    for(;i<ni;i++) s0+=p[i]*q[i]*r[i];
    e[j]=(s0+s1)+(s2+s3); } }
