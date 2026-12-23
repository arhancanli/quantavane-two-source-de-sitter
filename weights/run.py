SRC=r"""// NUMERICAL. s6: s5 with the weights max(om_i,0).
// usage: s1 SEED SECONDS MODE[bit1: with R_L, bit2: with R_B, bit4: beta fixed = arg] ... prints the lowest minima
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <chrono>
#include <algorithm>
#include <vector>
using namespace std; typedef double D; const int n=17;
struct O{D cw[3];D a,c,t,res,rc[3],rh[3],gi[3],rb[3],rf[3],rl[3],ti[3];D G,B,F,T,L,beta,f2,S,P[3][3],b[3][3],q[3],w[3],l[3];}; static int MODE=3; static D BF=0,PW=getenv("PW")?atof(getenv("PW")):20;static int PL=1;
static D ev(const D*x,O&o){
  D S[3][3]={{exp(x[0]),0,0},{x[3],exp(x[1]),0},{x[4],x[5],1}},(*P)[3]=o.P,(*b)[3]=o.b;for(int i=0;i<3;i++)for(int j=0;j<3;j++){P[i][j]=0;for(int k=0;k<3;k++)P[i][j]+=S[i][k]*S[j][k];}
  D nq=sqrt(x[6]*x[6]+x[7]*x[7]+x[8]*x[8])+1e-300;D*q=o.q;for(int i=0;i<3;i++)q[i]=x[6+i]/nq;
  // b = B S^T, norm of B normalised to beta
  D B2=0;for(int i=0;i<9;i++)B2+=x[8+i==16?16:9+i-(i==8?0:0)]*0;D BB[9];for(int i=0;i<8;i++)BB[i]=x[9+i];BB[8]=1;for(int i=0;i<9;i++)B2+=BB[i]*BB[i];
  o.beta=BF;D sc=sqrt(o.beta/B2);for(int i=0;i<3;i++)for(int j=0;j<3;j++){b[i][j]=0;for(int k=0;k<3;k++)b[i][j]+=sc*BB[3*i+k]*S[j][k];}
  D c[3][3],cP[3][3];for(int i=0;i<3;i++)for(int j=0;j<3;j++){int a=(i+1)%3,b1=(i+2)%3,e=(j+1)%3,f=(j+2)%3;c[i][j]=b[a][e]*b[b1][f]-b[a][f]*b[b1][e];cP[i][j]=P[a][e]*P[b1][f]-P[a][f]*P[b1][e];}
  D v[3],M[3][3],ad[3][3];for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;v[i]=q[j]*c[j][k]-q[k]*c[k][j];M[i][i]=q[j]*q[j]*cP[k][k]+q[k]*q[k]*cP[j][j];M[j][k]=M[k][j]=-q[i]*q[i]*cP[j][k];}
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){int a=(i+1)%3,b1=(i+2)%3,e=(j+1)%3,f=(j+2)%3;ad[i][j]=M[a][e]*M[b1][f]-M[a][f]*M[b1][e];}
  D dm=M[0][0]*ad[0][0]+M[0][1]*ad[0][1]+M[0][2]*ad[0][2];o.f2=0;D*w=o.w;for(int i=0;i<3;i++){w[i]=(ad[i][0]*v[0]+ad[i][1]*v[1]+ad[i][2]*v[2])/dm;o.f2+=w[i]*v[i];}
  o.B=o.F=o.T=o.S=0;D pen=0,trb=b[0][0]+b[1][1]+b[2][2],trP=P[0][0]+P[1][1]+P[2][2],trQ=q[0]+q[1]+q[2],dP=0,Hr[3][3],h2=0,kk=0,ca=0;
  if(trb<0){trb=-trb;for(int i=0;i<3;i++)for(int j=0;j<3;j++)b[i][j]=-b[i][j];} if(trQ>0){trQ=-trQ;for(int i=0;i<3;i++){q[i]=-q[i];w[i]=-w[i];}}
  for(int j=0;j<3;j++)dP+=P[0][j]*cP[0][j];for(int i=0;i<3;i++)for(int j=0;j<3;j++)Hr[i][j]=(i==j?trb*q[i]:0)-b[i][j]*q[j]-q[i]*b[j][i];
  for(int m=0;m<3;m++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)h2+=Hr[m][i]*P[i][j]*Hr[m][j]/dP;
  {D tpq=0,tp2=0;for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;kk+=.5*(q[j]-q[k])*(q[j]-q[k])*cP[i][i]/dP;tpq+=P[i][i]*q[i];for(int l=0;l<3;l++)tp2+=P[i][l]*P[i][l]*q[i]*q[l];}kk+=(tp2-.5*tpq*tpq)/dP;}
  D res=0;auto fun=[&](D L,bool set){D t=1+4*L+o.beta+o.f2,tb=t-1+10*L/t,sa=tb/trb,A2=sa*sa,bP=o.beta-2*tb+A2*trP,ka=10*L/t,cc=(2*L+ka*ka+o.f2+max(0.0,bP))/(-2*trQ);if(set){ca=cc*cc/A2;o.a=A2;o.c=cc;o.t=t;D r1=2*ca*kk+ca*h2,r2=8*L+ka*ka+o.f2+bP;res=(r1-r2)/(fabs(ca*kk)+r2);}
     return L*(20/t-6-100*L/(t*t))-o.f2-cc*cc/A2*h2;};
  {D l0=o.f2/14,l1=0;bool ok=false;D pv=fun(l0,false),bestF=-1e9,bl=l0;for(int z=0;z<40;z++){l1=l0*1.35+1e-12;D v=fun(l1,false);D rel=v/(o.f2+l1);if(rel>bestF){bestF=rel;bl=l1;}if(pv<0&&v>=0){ok=true;break;}l0=l1;pv=v;if(l1>.17)break;}
   if(ok){for(int z=0;z<40;z++){D m=.5*(l0+l1);(fun(m,false)<0?l0:l1)=m;}o.L=.5*(l0+l1);}else{pen=.2-min(0.0,max(-3.0,bestF));o.L=bl;}fun(o.L,true);}
  D ss=0;for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;D p=P[i][i],u[2]={P[i][j],P[i][k]},A=P[j][j],Bq=P[j][k],C=P[k][k],Dl=A*C-Bq*Bq;
    D nu[2]={(C*u[0]-Bq*u[1])/Dl,(A*u[1]-Bq*u[0])/Dl},mu=u[0]*nu[0]+u[1]*nu[1],vp=1/(p-mu),xx[2]={b[i][j],b[i][k]},y[2]={b[j][i],b[k][i]};D cc=nu[0]*xx[0]+nu[1]*xx[1];
    D ax=(C*xx[0]*xx[0]-2*Bq*xx[0]*xx[1]+A*xx[1]*xx[1])/Dl;
    o.rb[i]=max(0.0,ax-(mu>0?cc*cc/mu:0))+(mu>0?pow(b[i][i]*mu-cc*p,2)/mu*vp*vp:0)+p*vp*vp*(pow(y[0]-b[j][j]*nu[0]-b[j][k]*nu[1],2)+pow(y[1]-b[k][j]*nu[0]-b[k][k]*nu[1],2));
    D ww[2]={w[k],-w[j]};o.rf[i]=p*q[i]*q[i]*(C*ww[0]*ww[0]-2*Bq*ww[0]*ww[1]+A*ww[1]*ww[1])+Dl*(q[j]*q[j]*w[k]*w[k]+q[k]*q[k]*w[j]*w[j])+w[i]*w[i]*(q[j]*q[j]*u[0]*u[0]+q[k]*q[k]*u[1]*u[1]);
    o.rl[i]=2*o.L*mu*vp;o.S+=mu*vp;o.ti[i]=2*w[i]*(q[j]*xx[0]*y[1]-q[k]*xx[1]*y[0]);
    D pq=p*q[i]+A*q[j]+C*q[k];D RN=vp*vp*(pow(q[j]-q[k],2)*mu+p*(pow(q[i]-q[k],2)*nu[0]*nu[0]+pow(q[i]-q[j],2)*nu[1]*nu[1])),Rg=(pq*pq*mu/Dl-4*q[j]*q[k]*mu-4*p*q[i]*(q[k]*nu[0]*nu[0]+q[j]*nu[1]*nu[1]))*vp*vp;
    auto pp=[&](const D*x,const D*y){return A*x[0]*y[0]+Bq*(x[0]*y[1]+x[1]*y[0])+C*x[1]*y[1];};D et[2]={Hr[i][j],Hr[i][k]},RH=p*(pp(et,et)+2*Hr[i][i]*(u[0]*et[0]+u[1]*et[1])+mu*Hr[i][i]*Hr[i][i]);for(int m:{j,k}){D z[2]={Hr[m][j],Hr[m][k]},hm=u[0]*z[0]+u[1]*z[1];RH+=p*(p*Hr[m][i]*Hr[m][i]+2*Hr[m][i]*hm)+mu*pp(z,z);}RH*=vp*vp/Dl;
    o.rc[i]=ca*(RN+Rg);o.rh[i]=ca*RH;D R=(MODE&16?o.rc[i]:0)+(MODE&32?o.rh[i]:0)+o.rf[i]+(MODE&1?o.rl[i]:0)+(MODE&2?o.rb[i]:0);o.gi[i]=(R+o.ti[i])/(R+fabs(o.ti[i])+1e-300);ss+=exp(40*o.gi[i]);o.B+=o.rb[i];o.F+=o.rf[i];o.T+=o.ti[i];}
  {D X=P[0][1]*P[1][2]*P[2][0],nu_=0,de_=0,pp_=0;for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;D ci=P[i][i]*P[j][k]*P[j][k]/X-1;ci=P[i][i]*P[j][k]*P[j][k]-X;if(PL)ci=max(ci,0.0);D R=o.rf[i]+(MODE&1?o.rl[i]:0)+(MODE&2?o.rb[i]:0)+(MODE&16?o.rc[i]:0)+(MODE&32?o.rh[i]:0);o.cw[i]=ci;nu_+=ci*(R+o.ti[i]);de_+=fabs(ci)*(R+fabs(o.ti[i]));if((MODE&64)&&ci<0)pp_+=.3-ci/(1+fabs(ci));}
   o.G=nu_/(de_+1e-300);o.G+=pp_;}o.res=res;if((MODE&4)&&pen)o.G+=pen;if(MODE&8)o.G+=PW*res*res;return o.G==o.G?o.G:9;}
int main(int c,char**a){mt19937_64 g(atoi(a[1]));D sec=atof(a[2]);MODE=atoi(a[3]);normal_distribution<D>nd;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
  for(int z=4;z<c;z++){BF=atof(a[z]);D best=9;O bo;long st=0;D t1=el();vector<D> all;
    while(el()-t1<sec/(c-4)){st++;D x[n];for(int i=0;i<n;i++)x[i]=(i<3?.5:.8)*nd(g);x[2]=0;if(st%2){D S[3][3]={{exp(x[0]),0,0},{x[3],exp(x[1]),0},{x[4],x[5],1}};for(int i=0;i<8;i++)x[9+i]=S[i/3][i%3]+.2*nd(g);}
      O o;D H[n][n]={{0}},gr[n],f=ev(x,o);for(int i=0;i<n;i++)H[i][i]=.05;auto grad=[&](const D*x,D f,D*gr){D y[n];for(int i=0;i<n;i++)y[i]=x[i];O o;for(int i=0;i<n;i++){D h=1e-6;y[i]=x[i]+h;D p=ev(y,o);y[i]=x[i]-h;gr[i]=(p-ev(y,o))/(2*h);y[i]=x[i];}};grad(x,f,gr);
      for(int it=0;it<250;it++){D d[n],s=0;for(int i=0;i<n;i++){d[i]=0;for(int j=0;j<n;j++)d[i]-=H[i][j]*gr[j];s+=d[i]*gr[i];}
        if(s>=0){for(int i=0;i<n;i++){for(int j=0;j<n;j++)H[i][j]=0;H[i][i]=.05;d[i]=-.05*gr[i];}s=0;for(int i=0;i<n;i++)s+=d[i]*gr[i];}
        D m=0;for(int i=0;i<n;i++)m=max(m,fabs(d[i]));D al=m>.7?.7/m:1,y[n],fn=9;bool ok=false;for(int k=0;k<25;k++,al*=.4){for(int i=0;i<n;i++)y[i]=x[i]+al*d[i];fn=ev(y,o);if(fn<f+1e-4*al*s){ok=true;break;}}
        if(!ok||f-fn<1e-9)break;D g2[n];grad(y,fn,g2);D sy=0,Hy[n],yHy=0,yy[n],sv[n];for(int i=0;i<n;i++){yy[i]=g2[i]-gr[i];sv[i]=y[i]-x[i];sy+=yy[i]*sv[i];}
        if(sy>1e-14){for(int i=0;i<n;i++){Hy[i]=0;for(int j=0;j<n;j++)Hy[i]+=H[i][j]*yy[j];}for(int i=0;i<n;i++)yHy+=yy[i]*Hy[i];for(int i=0;i<n;i++)for(int j=0;j<n;j++)H[i][j]+=(1+yHy/sy)*sv[i]*sv[j]/sy-(Hy[i]*sv[j]+sv[i]*Hy[j])/sy;}
        for(int i=0;i<n;i++){x[i]=y[i];gr[i]=g2[i];}f=fn;}
      f=ev(x,o);all.push_back(f);if(f<best){best=f;bo=o;}}
    sort(all.begin(),all.end());printf("beta %.3g starts %ld min G %.4f (next %.4f %.4f) | B %.3g F %.3g T %.3g RL %.3g f2 %.3g S %.3g\n P %.3g %.3g %.3g | %.3g %.3g %.3g q %.3g %.3g %.3g w %.3g %.3g %.3g b",BF,st,best,all[min<size_t>(1,all.size()-1)],all[min<size_t>(3,all.size()-1)],bo.B,bo.F,bo.T,2*bo.L*bo.S,bo.f2,bo.S,bo.P[0][0],bo.P[1][1],bo.P[2][2],bo.P[1][2],bo.P[0][2],bo.P[0][1],bo.q[0],bo.q[1],bo.q[2],bo.w[0],bo.w[1],bo.w[2]);for(int i=0;i<9;i++)printf(" %.3g",bo.b[i/3][i%3]);printf("\n G_i %.3f %.3f %.3f L %.3g; B/F/L/T:",bo.gi[0],bo.gi[1],bo.gi[2],bo.L);for(int i=0;i<3;i++)printf(" | %.2g %.2g %.2g %.2g c%.2g h%.2g",bo.rb[i],bo.rf[i],bo.rl[i],bo.ti[i],bo.rc[i],bo.rh[i]);printf(" c_i %.3g %.3g %.3g",bo.cw[0],bo.cw[1],bo.cw[2]);printf(" a %.3g c %.3g t %.3g res(d) %.2g",bo.a,bo.c,bo.t,bo.res);puts("");}}
"""

# NUMERICAL, no local paths. One inequality: G = sum c_i(R_i+T_i)/sum c_i(R_i+|T_i|), c_i = max(-P_jk cof(P)_jk, 0), minimised over all shapes (P,b,q) on the scalar equations.
# G > 0 with a margin = the summed identity cannot hold = no solution. MODE bits: 1 R_L, 2 R_B, 4 penalty if no Lambda exists, 8 equation (d) by penalty, 16 curvature, 32 H.
# MODE 63 = everything; 31 = without the H squares; controls that must go clearly negative: 55 (without (d)), 7 (without (d), curvature, H).
import subprocess,time,os
open('s6.cpp','w').write(SRC); print(subprocess.run('g++ -O2 -std=c++17 -o s6 s6.cpp',shell=True,capture_output=True,text=True).stderr[-500:])
jobs=[(55,'0.5',120,20),(7,'0.5',120,20)]+[(63,b,1500,20) for b in ('0.001','0.02','0.1','0.3','0.6','1.0','1.4','1.8','2.1','2.3')]+[(63,b,1200,2000) for b in ('0.02','0.3','1.0','2.0')]+[(31,b,900,20) for b in ('0.3','1.5')]
run=[];k=0
while k<len(jobs) or run:
    while k<len(jobs) and len(run)<4:
        m,b,S,w=jobs[k]; run.append((jobs[k],subprocess.Popen(f'./s6 {900+k} {S} {m} {b}',shell=True,stdout=subprocess.PIPE,text=True,env=dict(os.environ,PW=str(w))))); k+=1
    time.sleep(3)
    for r in list(run):
        if r[1].poll() is not None: print('MODE,beta,seconds,PW',r[0],r[1].stdout.read()[-3000:],flush=True); run.remove(r)
print('RESULT done')
