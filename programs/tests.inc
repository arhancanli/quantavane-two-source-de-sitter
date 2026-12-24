// tests and controls (included by boxes.cpp)
static double rn(){return rand()/(RAND_MAX+1.0);}
static void show(char type,int ch,double x,double y,double t,double w,int k,double p,const Ev&r,int from,int to){printf("%c %d %a %a %a %a %d %a %d",type,ch,x,y,t,w,k,p,r.out?1:0);for(int i=from;i<to;i++)printf(" %a %a",r.t[i].l,r.t[i].h);printf("\n");}
// k random parameter points with one position each; the enclosures are printed as exact hexadecimal numbers and compared by points.py
static int points(long n,int seed){srand(seed);TEST=true;for(long i=0;i<n;){int ch=1+(i%5==4);double x,y,t;if(ch==1){x=rn()<.3?1-.4*std::pow(10,-4*rn()):rn();t=min(1.0,MU0/x)*(rn()<.3?std::pow(10,-6*rn()):rn());double top=min(16.0,(1-t)/(1+t)/x);y=-2+(top+2)*(rn()<.2?1-std::pow(10,-5*rn()):rn());if(rn()<.2)y=.3*(rn()-.3);}else{x=rn();y=rn()/16;t=rn();}
    Par o;if(!setpar(ch,I(x),I(y),I(t),o)||o.mu.h>=MU0||!(o.K.l>0)||!(o.l.l>0)||!(o.qh.l>0)||!(t>0))continue;double w=ch==1?-.5+1.5*rn():0;if(ch==1)setw(o,w);
    int k=ch==2?(rn()<.5?0:3+(rn()<.5)):(int)(7*rn());if(k<=2&&((o.la.l>=.1)!=(k==0)))continue;double p;double ma=t/(t+S1);
    if(k==0)p=o.a.h/o.la.l*rn();else if(k==1)p=L1+(1-L1)*rn();else if(k==2)p=rn();else if(k==3)p=ma+(MA-ma)*rn();else if(k==4)p=S1+(ch==2?1-S1:.5-S1)*rn();else if(k==5)p=V0+(.5-V0)*rn();else p=V0/(V0+o.K.h)*rn();
    i++;if(ch==1){Ev a,b,c;eval(o,k,p,p,TH|BAR,a);show(k<5?'F':'N',ch,x,y,t,w,k,p,a,0,10);eval(o,k,p,p,NEG,b);show(k<5?'f':'n',ch,x,y,t,w,k,p,b,0,2);}
    if(k<5){Ev c;eval(o,k,p,p,TWO,c);show('G',ch,x,y,t,w,k,p,c,0,1);}}
  TEST=false;return 0;}
static int control(){int res=0;srand(7);typedef __int128 Z;long bad=0,exact=0;auto big=[](){long k=((long)(rand()&0x3fffffff)<<12)|(rand()&4095);return rand()&1?k:-k;};
  for(int i=0;i<50000;i++){long a=big(),b=big(),c=big()>>(rand()%36),d=big()>>(rand()%36);I x((double)min(a,b),(double)max(a,b)),y((double)min(c,d),(double)max(c,d)),p=x*y,s=x*I(ldexp(1.0,16))+y,u=sq(x);Z e[4]={(Z)a*c,(Z)a*d,(Z)b*c,(Z)b*d},lo=e[0],hi=e[0];for(Z q:e){lo=q<lo?q:lo;hi=q>hi?q:hi;}
    bad+=(Z)p.l>lo||(Z)p.h<hi;exact+=(Z)p.l==lo&&(Z)p.h==hi;Z sl=((Z)min(a,b)<<16)+min(c,d),sh=((Z)max(a,b)<<16)+max(c,d);bad+=(Z)s.l>sl||(Z)s.h<sh;Z aa=(Z)a*a,bb=(Z)b*b,top=aa>bb?aa:bb;bad+=(Z)u.h<top||(Z)u.l>(a>0==b>0?(aa<bb?aa:bb):0);
    if(b){I r=rec(I((double)b))*I((double)b);bad+=!(r.l<=1&&r.h>=1&&r.h-r.l<1e-15);I q=root(sq(I((double)b)));bad+=!(q.l<=std::labs(b)&&q.h>=std::labs(b));}}
  I third=rec(I(3));bad+=!(third.l<third.h)||!((third*I(3)).l<1);printf("arithmetic against 128-bit integers: 50000 rounds, wrong %ld, exact products %ld\n",bad,exact);res|=bad!=0;bad=0;
  for(int i=0;i<4000;i++){double x=std::exp(30*(rn()-.6)),y=12*rn(),v=.5*rn(),z=.28*rn();I a=Ln(x)+Ln(7.0)-Ln(7*x);bad+=!(a.l<=1e-15&&a.h>=-1e-15&&a.h-a.l<1e-9);I b=expo(y)*expo(-y);bad+=!(b.l<=1&&b.h>=1);I c=I(1)+I(y)*Phi1(I(y))-expo(y);bad+=!(c.l<=0&&c.h>=0);
    I g=-(Ln(1-v));I d=I(v)+I(v)*I(v)*P2(v)-g;bad+=!(d.l<=2e-16&&d.h>=-2e-16);double R=(std::expm1(-z*std::log1p(-v))/(z*v)-1)/v;I r=Rend(v,z);if(v>1e-3&&z>1e-3)bad+=!(r.l<=R+1e-9&&r.h>=R-1e-9&&r.h-r.l<1e-12);}
  printf("functions: 4000 rounds, wrong %ld\n",bad);res|=bad!=0;
  // small boxes: closed; with a false bound in the same test (WRONG) not closed; with one accepted cell left out the cover test must say so
  int ok=0,wr=0,tot=0,sk[7]={0},no[7]={0};for(int i=0;i<60;i++){int ch=1+(i%6==5);double x=ch==1?.15+.8*rn():.2+.4*rn(),t=ch==1?min(.5,MU0/x)*(.1+.8*rn()):.3*rn(),y=ch==1?-.3+rn()*(min(3.0,.8*(1-t)/(1+t)/x)+.3):.06*rn(),h=1e-6;I u(x,x+h),v(y,y+h),w(t,t+h);tot++;WRONG=0;int r=decide(ch,u,v,w,true);ok+=r>0;if(r<2)continue;
    for(int k=0;k<7;k++){SKIP=k;long b0=broken;Par o;setpar(ch,u,v,w,o);if(r==2&&usedw!=0)setw(o,usedw);bool z=range(o,r==3?2:usedw!=0?1:0);if(skipped){sk[k]++;no[k]+=!z&&broken>b0;}SKIP=-1;}
    if(r==2){WRONG=5/x;wr+=decide(1,u,v,w,true)==2;WRONG=0;}}
  broken=0;printf("small boxes: closed %d of %d, with a false bound %d\n",ok,tot,wr);res|=ok<tot||wr>0;for(int k=0;k<7;k++){printf("cell of kind %d left out: tried %d, noticed %d\n",k,sk[k],no[k]);res|=sk[k]!=no[k]||sk[k]<3;}
  int sec=0,ts=0;for(int i=0;i<60;i++){double x=.15+.6*rn(),t=min(.5,MU0/x)*(.1+.8*rn()),y=-.4*rn();Par o;if(!setpar(1,I(x),I(y),I(t),o)||!(o.K.l>0)||!(o.l.l>0))continue;ts++;sec+=range(o,2);}broken=0;printf("test 2 at points with ga < 0 (false there): tried %d, accepted %d\n",ts,sec);res|=sec>0||ts<20;
  printf("RESULT control %s\n",res?"FAILED":"OK");return res;}
// k random parameter points; the root box around each is halved until a box around the point is closed; the point, the test used and w are printed for rules.py
static int sample(long n,int seed){srand(seed);long i=0,no=0;while(i<n){int ch=1+(i%7==6);double x,y,t;if(ch==1){x=rn()<.25?1-.4*std::pow(10,-3*rn()):rn();t=min(1.0,MU0/x)*(rn()<.3?std::pow(10,-3*rn()):rn());double top=min(16.0,(1-t)/(1+t)/x);y=-2+(top+2)*(rn()<.3?1-std::pow(10,-3*rn()):rn());}else{x=rn();y=rn()/16;t=rn();}
    Par o;if(!setpar(ch,I(x),I(y),I(t),o)||o.mu.h>=MU0||!(o.K.l>0)||!(o.l.l>0)||!(o.qh.l>0)||!(t>0))continue;i++;Box q;double X[3]={x,y,t};int p=0;for(int d=0;d<3;d++){int a=(int)((X[d]-LOW[ch][d])/(UPP[ch][d]-LOW[ch][d])*NUM[ch][d]);p=p*NUM[ch][d]+min(a,NUM[ch][d]-1);}q=rootbox(ch,p);
    int r=0;double W=1;for(int j=0;j<60&&!r&&W>1e-5;j++){int d=0;for(int m=1;m<3;m++)if(wid(ch,q,m)>wid(ch,q,d))d=m;W=wid(ch,q,d);r=decide(ch,I(q.x[0],q.x[1]),I(q.x[2],q.x[3]),I(q.x[4],q.x[5]),W<.03);if(!r){double m=.5*(q.x[2*d]+q.x[2*d+1]);if(X[d]<m)q.x[2*d+1]=m;else q.x[2*d]=m;}}
    no+=r<2;printf("H %d %a %a %a %d %a\n",ch,x,y,t,r,r==2?usedw:0);}
  if(no)fprintf(stderr,"%ld points not closed or called empty\n",no);return no>0;}
