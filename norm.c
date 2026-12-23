/* norm.c: values modulo a prime of the eliminant of four polynomial equations in v1,v2,v3 with one parameter x.
   Input file: lines "eq e1 e2 e3 deg c0..cdeg" ; eq 0 = quadratic (v1^2 coefficient free of v2,v3), eq 1 = linear in v1,
   eq 2 = no v1 (cubic in v2,v3), eq 3 = cubic in v1.
   R(x) = (p^6 L)^3 * prod_{18 common zeros of eq 0,1,2} eq3 , L = leading coefficient of T(v3)=Res_v2(eq2, F),
   F = eq0 after v1=-b/a times a^2.  This is the multivariate resultant up to a constant (Poisson formula).
   usage: norm file N nprimes outfile [kx k-exponents...] ; prints for every prime p and x=1..N the values R(x). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u; typedef unsigned __int128 W;
static u p,pinv,r2,one;
static inline u red(W a){ u m=(u)a*pinv; u t=(u)(((W)m*p)>>64); u h=(u)(a>>64); return h>=t?h-t:h+p-t; }
static inline u M(u a,u b){return red((W)a*b);}
static inline u A(u a,u b){u c=a+b;return c>=p?c-p:c;}
static inline u S(u a,u b){return a>=b?a-b:a+p-b;}
static u pw(u a,u e){u r=one;while(e){if(e&1)r=M(r,a);a=M(a,a);e>>=1;}return r;}
static u inv(u a){return pw(a,p-2);}
static u to(u a){return M(a%p,r2);} static u from(u a){return red((W)a);}
static void setp(u q){p=q;u x=1;for(int i=0;i<6;i++)x*=2-q*x;pinv=x;one=(u)((((W)1)<<64)%q);r2=(u)(((W)one*one)%q);}
static u mulm(u a,u b,u m){return (u)((W)a*b%m);} static u powm(u a,u e,u m){u r=1;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isp(u n){static const u b[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++)if(n%b[i]==0)return n==b[i];u d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u x=powm(b[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int j=1;j<s;j++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
/* univariate polynomials in v3, arrays with degree */
#define D 64
typedef struct{int d;u c[D];} P;
static void norm(P*a){while(a->d>=0&&a->c[a->d]==0)a->d--;}
static P mul(const P*a,const P*b){P r;if(a->d<0||b->d<0){r.d=-1;return r;}r.d=a->d+b->d;memset(r.c,0,sizeof(u)*(r.d+1));for(int i=0;i<=a->d;i++)if(a->c[i])for(int j=0;j<=b->d;j++)r.c[i+j]=A(r.c[i+j],M(a->c[i],b->c[j]));norm(&r);return r;}
static P add(const P*a,const P*b,u k){P r;int n=a->d>b->d?a->d:b->d;r.d=n;for(int i=0;i<=n;i++){u x=i<=a->d?a->c[i]:0,y=i<=b->d?b->c[i]:0;r.c[i]=A(x,M(k,y));}norm(&r);return r;}
static void rem(P*a,const P*T){ /* T monic */ for(int i=a->d;i>=T->d;i--){u q=a->c[i];if(q)for(int j=0;j<T->d;j++)a->c[i-T->d+j]=S(a->c[i-T->d+j],M(q,T->c[j]));a->c[i]=0;}if(a->d>=T->d)a->d=T->d-1;norm(a);}
static P mm(const P*a,const P*b,const P*T){P r=mul(a,b);rem(&r,T);return r;}
static P C(u c){P r;r.d=c?0:-1;r.c[0]=c;return r;}
static u res(P a,P b){ /* Res(a,b) */ u r=one;if(a.d<0||b.d<0)return 0;while(b.d>0){if(a.d<b.d){if((a.d&1)&&(b.d&1))r=S(0,r);P t=a;a=b;b=t;continue;}u iv=inv(b.c[b.d]);int da=a.d;
  for(int i=a.d;i>=b.d;i--){u q=M(a.c[i],iv);if(q)for(int j=0;j<=b.d;j++)a.c[i-b.d+j]=S(a.c[i-b.d+j],M(q,b.c[j]));}norm(&a);if(a.d<0)return 0; if((a.d&1)&&(b.d&1)){} 
  /* Res(a,b)=(-1)^{b.d*(da-a'.d)}... use Res(b,a) relation */ {u l=pw(b.c[b.d],da-a.d); if((b.d&1)&&((da-a.d)&1))l=S(0,l); r=M(r,l);} } return M(r,pw(b.c[0],a.d)); }
static int invmod(const P*a,const P*T,P*out){P r0=*T,r1=*a,s0=C(0),s1=C(one);rem(&r1,T);if(r1.d<0)return 0;while(r1.d>0){u iv=inv(r1.c[r1.d]);P q;q.d=r0.d-r1.d;memset(q.c,0,sizeof(q.c));for(int i=r0.d;i>=r1.d;i--){u z=M(r0.c[i],iv);q.c[i-r1.d]=z;if(z)for(int j=0;j<=r1.d;j++)r0.c[i-r1.d+j]=S(r0.c[i-r1.d+j],M(z,r1.c[j]));}norm(&r0);P t=mul(&q,&s1);P n=add(&s0,&t,S(0,one));s0=s1;s1=n;P tt=r0;r0=r1;r1=tt;if(r1.d<0)return 0;}
 u iv=inv(r1.c[0]);for(int i=0;i<=s1.d;i++)s1.c[i]=M(s1.c[i],iv);rem(&s1,T);*out=s1;return 1;}
/* equations */
typedef struct{int q,e[3],d;char**s;u*c;} T0; static T0 tt[200];static int nt;
static u cs[4][4][4][4];
static u strm(const char*s){int n=0;if(*s=='-'){n=1;s++;}u r=0;while(*s){r=(u)(((W)r*10+(*s-'0'))%p);s++;}return to(n?(r?p-r:0):r);}
/* bivariate in v2 (index), v3 (poly) */
typedef struct{int d;P c[12];} B;
static B bm(const B*a,const B*b){B r;r.d=a->d+b->d;for(int i=0;i<=r.d;i++)r.c[i]=C(0);for(int i=0;i<=a->d;i++)for(int j=0;j<=b->d;j++){P t=mul(&a->c[i],&b->c[j]);r.c[i+j]=add(&r.c[i+j],&t,one);}return r;}
static B ba(const B*a,const B*b,u k){B r;r.d=a->d>b->d?a->d:b->d;P z=C(0);for(int i=0;i<=r.d;i++)r.c[i]=add(i<=a->d?&a->c[i]:&z,i<=b->d?&b->c[i]:&z,k);return r;}
static B coef(int q,int e1,int deg){B r;r.d=deg<0?0:deg;r.c[0]=C(0);for(int i=0;i<=deg;i++){r.c[i].d=deg-i;for(int j=0;j<=deg-i;j++)r.c[i].c[j]=cs[q][e1][i][j];norm(&r.c[i]);}return r;}
static u peval(const P*a,u x){u r=0;for(int i=a->d;i>=0;i--)r=A(M(r,x),a->c[i]);return r;}
static P interp(u*y,int n,const u*iv){ /* nodes 0..n-1, newton */ u c[D];for(int i=0;i<n;i++)c[i]=y[i];for(int j=1;j<n;j++)for(int i=n-1;i>=j;i--)c[i]=M(S(c[i],c[i-1]),iv[j]);
 P r=C(c[n-1]);for(int i=n-2;i>=0;i--){P f;f.d=1;f.c[1]=one;f.c[0]=S(0,to(i));r=mul(&r,&f);P k=C(c[i]);r=add(&r,&k,one);}return r;}
static u det(u a[12][12],int n){u r=one;for(int i=0;i<n;i++){int k=i;while(k<n&&!a[k][i])k++;if(k==n)return 0;if(k!=i){for(int j=i;j<n;j++){u t=a[i][j];a[i][j]=a[k][j];a[k][j]=t;}r=S(0,r);}r=M(r,a[i][i]);u iv=inv(a[i][i]);for(k=i+1;k<n;k++)if(a[k][i]){u f=M(a[k][i],iv);for(int j=i;j<n;j++)a[k][j]=S(a[k][j],M(f,a[i][j]));}}return r;}
static int one_value(u x,const u*iv,u*Rout,u*Lout){
 for(int i=0;i<nt;i++){u r=0;for(int j=tt[i].d;j>=0;j--)r=A(M(r,x),tt[i].c[j]);cs[tt[i].q][tt[i].e[0]][tt[i].e[1]][tt[i].e[2]]=r;}
 B E3=coef(2,0,3),a=coef(1,1,2),b=coef(1,0,3),q=coef(0,1,1),r=coef(0,0,2);u pp=cs[0][2][0][0];
 B t1=bm(&b,&b),t2=bm(&q,&a);t2=bm(&t2,&b);B t3=bm(&a,&a);t3=bm(&r,&t3);B F;
 for(int i=0;i<=t1.d;i++)for(int j=0;j<=t1.c[i].d;j++)t1.c[i].c[j]=M(t1.c[i].c[j],pp);
 F=ba(&t1,&t2,S(0,one));F=ba(&F,&t3,one); /* degree 6 */
 u y0[19],y1[19],y2[19];
 for(int k=0;k<19;k++){u z=to(k),e[4],f[7];for(int i=0;i<4;i++)e[i]=i<=E3.d?peval(&E3.c[i],z):0;for(int i=0;i<7;i++)f[i]=i<=F.d?peval(&F.c[i],z):0;
  u m[12][12];memset(m,0,sizeof m); /* Sylvester 9x9, columns descending powers v2^8..v2^0 */
  for(int i=0;i<6;i++)for(int j=0;j<4;j++)m[i][i+3-j]=e[j]; for(int i=0;i<3;i++)for(int j=0;j<7;j++)m[6+i][i+6-j]=f[j]; y0[k]=det(m,9);
  for(int w=0;w<2;w++){memset(m,0,sizeof m); /* first subresultant: 5 shifts of e, 2 of f, powers v2^7..v2^2 and then v2^1 or v2^0 */
   u g[7][8];memset(g,0,sizeof g);for(int i=0;i<5;i++)for(int j=0;j<4;j++)g[i][i+3-j]=e[j];for(int i=0;i<2;i++)for(int j=0;j<7;j++)g[5+i][i+6-j]=f[j];
   for(int i=0;i<7;i++){for(int j=0;j<6;j++)m[i][j]=g[i][j];m[i][6]=g[i][6+w];} if(w==0)y1[k]=det(m,7);else y2[k]=det(m,7);} }
 P T=interp(y0,19,iv),s1=interp(y1,19,iv),s0=interp(y2,19,iv); if(T.d!=18)return 0; u L=T.c[18];u li=inv(L);for(int i=0;i<=18;i++)T.c[i]=M(T.c[i],li);
 P i1,v2,v3,v1,h;if(!invmod(&s1,&T,&i1))return 0;v2=mm(&s0,&i1,&T);for(int i=0;i<=v2.d;i++)v2.c[i]=S(0,v2.c[i]);v3.d=1;v3.c[0]=0;v3.c[1]=one;
 P v2p[4],v3p[4],v1p[4];v2p[0]=v3p[0]=v1p[0]=C(one);for(int i=1;i<4;i++){v2p[i]=mm(&v2p[i-1],&v2,&T);v3p[i]=mm(&v3p[i-1],&v3,&T);}
 P aa=C(0),bb=C(0);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i+j<4){P t=mm(&v2p[i],&v3p[j],&T);if(cs[1][1][i][j])aa=add(&aa,&t,cs[1][1][i][j]);if(cs[1][0][i][j])bb=add(&bb,&t,cs[1][0][i][j]);}
 if(!invmod(&aa,&T,&i1))return 0;v1=mm(&bb,&i1,&T);for(int i=0;i<=v1.d;i++)v1.c[i]=S(0,v1.c[i]);for(int i=1;i<4;i++)v1p[i]=mm(&v1p[i-1],&v1,&T);
 P acc[4];for(int w=0;w<4;w++)acc[w]=C(0);
 for(int i=0;i<4;i++)for(int j=0;i+j<4;j++){P t=mm(&v2p[i],&v3p[j],&T);for(int w=0;w+i+j<4;w++)if(cs[3][w][i][j])acc[w]=add(&acc[w],&t,cs[3][w][i][j]);}
 P e=C(0);for(int w=0;w<4;w++){P t=mm(&acc[w],&v1p[w],&T);e=add(&e,&t,one);}
 u n=res(T,e);u pl=M(pw(pp,6),L);*Rout=M(n,pw(pl,3));*Lout=L;return 1;}
int main(int c,char**v){ if(c<5)return 2;FILE*f=fopen(v[1],"r");int N=atoi(v[2]),K=atoi(v[3]);int skip=c>5?atoi(v[5]):0;static char bf[1<<16];
 while(fgets(bf,sizeof bf,f)){T0*t=&tt[nt];char*s=strtok(bf," \n");t->q=atoi(s);for(int i=0;i<3;i++)t->e[i]=atoi(strtok(0," \n"));t->d=atoi(strtok(0," \n"));t->s=malloc(sizeof(char*)*(t->d+1));t->c=malloc(sizeof(u)*(t->d+1));for(int i=0;i<=t->d;i++)t->s[i]=strdup(strtok(0," \n"));nt++;}
 fclose(f);FILE*o=fopen(v[4],"wb");u q=((u)1<<62)-1;int done=0;
 while(done<K){while(!isp(q))q-=2;setp(q);if(skip-->0){q-=2;continue;}u iv[20];for(int i=1;i<20;i++)iv[i]=inv(to(i));for(int i=0;i<nt;i++)for(int j=0;j<=tt[i].d;j++)tt[i].c[j]=strm(tt[i].s[j]);
  u*R=malloc(sizeof(u)*(N+1));int bad=0;R[0]=q;for(int x=1;x<=N;x++){u r,l;if(!one_value(to(x),iv,&r,&l)){bad++;R[x]=~0ull;}else R[x]=from(r);}
  fwrite(R,8,N+1,o);free(R);if(done==0||bad)fprintf(stderr,"prime %llu: %d points without generic position\n",(unsigned long long)q,bad);done++;q-=2;}
 fclose(o);return 0;}
