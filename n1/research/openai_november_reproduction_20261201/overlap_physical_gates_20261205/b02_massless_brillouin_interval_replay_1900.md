# Reproduction code: massless Brillouin Duffy certificate

The blocks reproduce the interval calculation. To run either program, prepend its C source to its Python wrapper as `SRC = r'''...'''` and use Linux with GNU gcc/as/ld, NumPy, and x86-64 IEEE round-to-nearest. The wrapper assembles/links to anonymous memfd RAM handles (no project changes); an ordinary temporary standalone C compilation is equally valid. The third Python block verifies NumPy Gauss node and weight inputs with outward high precision. C code computes bounded balls using explicit inflated arithmetic centers and analytic derivative radii; separate rounded quadrature arithmetic is enclosed in the proof note.

## C Bernstein-domain validator
```c

#include <math.h>
#include <complex.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef double complex Z;
typedef struct{Z z;double r;}B;
static const double PI=3.14159265358979323846;
static const double E=3e-12;
static inline double ab(Z z){return sqrt(creal(z)*creal(z)+cimag(z)*cimag(z));}
static inline B ball(Z z,double r){return (B){z,r+E*(1+fabs(creal(z))+fabs(cimag(z))+r)};}
static inline B plus(B a,B b){return ball(a.z+b.z,a.r+b.r);}
static inline B times(B a,B b){return ball(a.z*b.z,ab(a.z)*b.r+ab(b.z)*a.r+a.r*b.r);}
static inline B sc(B a,double q){return ball(a.z*q,fabs(q)*a.r);}
static inline B invsign(B a){return (B){-a.z,a.r};}
static inline B realbox(double x,double y){return ball((x+y)*.5,(y-x)*.5);}
static double CU(double x){
 if(x<1.1)return 1/(1-.5*x*x)+E;
 double s=1;int n=(int)ceil(x+E);
 for(int i=0;i<n;i++)s*=3;return s+E;
}
static Z fun(Z z,int sinc_){
 Z z2=z*z,q=1,s=1;
 for(int n=1;n<=22;n++){q*= -z2/((2*n)*(2*n+(sinc_?1:-1)));s+=q;}
 return s;
}
static B trig(B a,int sinc_){
 return ball(fun(a.z,sinc_),(sinc_?.5:1.)*CU(fabs(cimag(a.z))+a.r)*a.r+E);
}
static double lam=1.8,A,Bb,maxw,maxphase,minh,mind,maxH,maxX,stoppinf=0,width;
static uint64_t count,leaf,skips,deep;
static int fam,part,dims,FINE=0;
static double targetH=.2,targetD=.4;
static int outside(double *lo,double *hi){
 double dx=lo[0]>.5?lo[0]-.5:(hi[0]<.5?.5-hi[0]:0.);
 if(fam==0 && part==1){
  if(lo[1]>.23*hi[0]+E)return 1;
  return 0;
 }
 return dx*dx/(A*A)+lo[1]*lo[1]/(Bb*Bb)>1+E;
}
static int trybox(double *l,double *r){
 B z=ball((l[0]+r[0])*.5+I*(l[1]+r[1])*.5,
   sqrt((r[0]-l[0])*(r[0]-l[0])+(r[1]-l[1])*(r[1]-l[1]))*.5);
 B a,b[4]={ball(1,0)}; 
 if(fam==0){
  a=(part==0)?sc(z,PI/2):sc(z,PI);
  for(int i=1;i<4;i++)b[i]=realbox(l[i+1],r[i+1]);
 }else if(fam==1){
  a=sc(realbox(l[2],r[2]),PI);b[1]=z;b[2]=realbox(l[3],r[3]);b[3]=realbox(l[4],r[4]);
 }else{
  a=sc(realbox(l[2],r[2]),PI);z=sc(plus(z,ball(part,0)),.5);
  for(int i=1;i<4;i++)b[i]=times(z,realbox(l[i+2],r[i+2]));
 }
 B c=ball(-1,0), u=ball(1,0), rr=ball(0,0),w[4],si[4];
 double sn=0;
 for(int i=0;i<4;i++){
  B t=times(a,b[i]);
  w[i]=plus(ball(1,0),invsign(trig(t,0)));
  si[i]=times(b[i],trig(t,1));
  rr=plus(rr,times(si[i],si[i]));c=plus(c,w[i]);
  sn+=ab(si[i].z)+si[i].r+E;
  for(int j=0;j<i;j++)u=plus(u,sc(times(w[i],w[j]),2));
 }
 double cd=(creal(u.z)>=0)?ab(u.z):fabs(cimag(u.z));
 double ud=ab(u.z)-u.r-E;
 if(ud<=0||cd-u.r<=1e-10)return 0;
 double m=ab(u.z),hu,hv;
 if(creal(u.z)>=0){hu=sqrt((m+creal(u.z))*.5);hv=cimag(u.z)/(2*hu);}
 else{hv=copysign(sqrt((m-creal(u.z))*.5),cimag(u.z));hu=cimag(u.z)/(2*hv);}
 if(hu<.05)return 0;
 B h=ball(hu+I*hv,u.r/(2*sqrt(ud))+20*E);
 double Hlo=creal(h.z)-h.r-E;
 B dd=plus(plus(rr,h),c);
 double Dlo=creal(dd.z)-dd.r-E;
 if(Hlo<targetH||Dlo<targetD)return 0;
 B nm=plus(plus(h,invsign(c)),times(a,a));
 double wm=(ab(a.z)+a.r+sn*(ab(nm.z)+nm.r)/Dlo)*.5+E;
 double X=ab(c.z)+c.r+(ab(a.z)+a.r)*sn;
 if(FINE && (wm>60 || X/Hlo>60))return 0;
 if(wm>maxw)maxw=wm;
 if((fabs(cimag(h.z))+h.r)/Hlo>maxphase)maxphase=(fabs(cimag(h.z))+h.r)/Hlo;
 if(Hlo<minh)minh=Hlo;if(Dlo<mind)mind=Dlo;if(X>maxX)maxX=X;
 if(ab(h.z)+h.r>maxH)maxH=ab(h.z)+h.r;
 return 1;
}
static int rec(double *lo,double *hi,int level){
 count++; if(level>deep)deep=level;
 if(outside(lo,hi)){skips++;return 1;}
 if(trybox(lo,hi)){leaf++;return 1;}
 int dim=-1;double h=-1;
 for(int i=0;i<dims;i++){
  double wt=(i<2?1.25:1);
  if(fam && i==2)wt=1.25;
  double w=(hi[i]-lo[i])*wt;
  if(w>h){dim=i;h=w;}
 }
 if(level>=80 || count>150000000){
  printf("FAIL level %d count %lld:",level,(long long)count);for(int i=0;i<dims;i++)printf(" (%g,%g)",lo[i],hi[i]);printf("\n");fflush(stdout);return 0;
 }
 double save_hi=hi[dim],save_lo=lo[dim],mid=(save_lo+save_hi)*.5;
 hi[dim]=mid; int ok=rec(lo,hi,level+1); hi[dim]=save_hi;
 if(!ok)return 0;
 lo[dim]=mid; ok=rec(lo,hi,level+1);lo[dim]=save_lo;
 return ok;
}
void check(int fam_,int part_,double lam_,double H_,double D_,int fine){
 fam=fam_; part=part_;lam=lam_;dims=(fam==2)?6:5;
 targetH=H_;targetD=D_;FINE=fine;
 A=(lam+1/lam)/4+E;Bb=(lam-1/lam)/4+E;
 double lo[6]={.5-A-E,0,0,0,0,0},hi[6]={.5+A+E,Bb+E,1,1,1,1};
 if(fam==0&&part==1){lo[0]=0;hi[0]=(1.5+A)/2+2*E;hi[1]=Bb/2+E;}
 count=leaf=skips=deep=0;maxw=maxphase=maxH=maxX=0;minh=mind=1e99;
 int ok=rec(lo,hi,0);
 printf("fam=%d part=%d lam=%g ok=%d count=%lld leaves=%lld skipped=%lld deep=%lld Hlo=%g Dlo=%g W=%g phase=%g H=%g X=%g\n",fam,part,lam,ok,(long long)count,(long long)leaf,(long long)skips,(long long)deep,minh,mind,maxw,maxphase,maxH,maxX);fflush(stdout);
}
```

## Validator Python harness
```python

import os,ctypes,subprocess,numpy as np
from numpy.polynomial.legendre import leggauss
src=SRC.encode()
asm=subprocess.run(['gcc','-O3','-fcx-limited-range','-fPIC','-fno-math-errno','-ffp-contract=off','-x','c','-S','-o','-','-'],input=src,stdout=subprocess.PIPE,check=True).stdout
obj,so=os.memfd_create('obj'),os.memfd_create('so')
paths=[f'/proc/self/fd/{o}' for o in (obj,so)]
subprocess.run(['as','-o',paths[0],'-'],input=asm,pass_fds=(obj,so),check=True)
subprocess.run(['ld','-shared','-o',paths[1],paths[0]],pass_fds=(obj,so),check=True)

lib=ctypes.CDLL(paths[1]);check=lib.check
check.argtypes=[ctypes.c_int]*2+[ctypes.c_double]*3+[ctypes.c_int]
def call(f,p,l):check(f,p,l,.25,.5,0)
for f,p,l in [(0,0,1.8),(0,1,1.8),(1,0,1.8),(2,0,1.8),(2,1,1.8)]:call(f,p,l)
```

## C tensor quadrature
```c

#include <math.h>
#include <stdio.h>
typedef struct {double a,b,c,d;} Q;
static inline Q add(Q x,Q y){return (Q){x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d};}
static inline Q scale(Q x,double y){return (Q){x.a*y,x.b*y,x.c*y,x.d*y};}
static inline Q cj(Q x){return (Q){x.a,-x.b,-x.c,-x.d};}
static inline double dot(Q x,Q y){return x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d;}
static inline Q mul(Q x,Q y,double s){
 return(Q){dot(x,y),x.a*y.b+x.b*y.a+s*(x.c*y.d-x.d*y.c),x.a*y.c+x.c*y.a+s*(x.d*y.b-x.b*y.d),x.a*y.d+x.d*y.a+s*(x.b*y.c-x.c*y.b)};
}
static inline double chis(Q Wp,Q Wq,Q E,double h,double g,double ap,double aq,Q y,double sg){
 Q yt=cj(y),wpE=mul(Wp,E,sg),wqE=mul(Wq,E,sg);
 Q Zp=scale(add(wpE,scale(mul(cj(Wp),y,sg),-1)),1/g);
 Q Zq=scale(add(wqE,scale(mul(cj(Wq),yt,sg),-1)),1/h);
 double yy=y.a*y.a+y.b*y.b+y.c*y.c+y.d*y.d;
 return 2*(-(aq*dot(wpE,yt)+ap*dot(wqE,y))/(h*g)+ap*aq*yy*(1/(h*g)+.25/(h*h)+.25/(g*g))-dot(Zp,Zq));
}

typedef struct {double s,c;} Tr;
static inline Tr tr(double x){
 double s=1.0,c=1.0,a=1.0,b=1.0,z=-x*x;
 for(int i=1;i<=20;i++){a*=z/((2*i)*(2*i+1));b*=z/((2*i)*(2*i-1));s+=a;c+=b;}
 return (Tr){x*s,c};
}
static inline double f(Tr T1,Tr T2,Tr T3,Tr P,Tr Qq,double ap,double aq,int sg){
 double s1=T1.s,s2=T2.s,s3=T3.s,a=s1,b=sqrt(s2*s2+s3*s3),c1=T1.c,u=P.s,v=sg*Qq.s;
 double S=s1*s1+s2*s2+s3*s3,w=3-c1-T2.c-T3.c,c=w-P.c,d=w-Qq.c;
 double h=sqrt(c*c+S+u*u),g=sqrt(d*d+S+v*v);
 double dp=((h-c)+ap*ap)/((S+u*u)/(ap*ap)+h+c)/ap;
 double dq=((g-d)+aq*aq)/((S+v*v)/(aq*aq)+g+d)/aq;
 Q Wp={.5*ap,-.5*a*dp,-.5*b*dp,-.5*u*dp},Wq={.5*aq,-.5*a*dq,-.5*b*dq,-.5*v*dq};
 Q E={a,c1,0,0}; double den=h+g,ya=a*(c+d+2*c1)/den,yx=c1*(c-d)/den,yy=-c1*(u-v)/den,yz=-a*(u-v)/den;
 double val=chis(Wp,Wq,E,h,g,ap,aq,(Q){ya,yx,yy,yz},1)+chis(Wp,Wq,E,h,g,ap,aq,(Q){ya,yx,-yy,yz},-1);
 double lc=Qq.c*P.c+v*u,ls=v*P.c-Qq.c*u;
 double ar=-1, ai=0;
 const double wv[4]={-1,-1,5,-2};
 for(int i=0;i<4;i++){double br=ar*lc-ai*ls+wv[i]; ai=ar*ls+ai*lc; ar=br;}
 double c3=lc*(4*lc*lc-3),s3_=ls*(3-4*ls*ls);
 return val*(c3*(ar*ar-ai*ai)-s3_*(2*ar*ai));
}
void run(int n0,int n1,int n2,int n3,int n4,
 const double *x0,const double *x1,const double *x2,const double *x3,const double *x4,
 const double *w0,const double *w1,const double *w2,const double *w3,const double *w4,
 int typ,int sg,int part,int spart,double *out){
 long double sum=0,ab=0;
 double pi=3.14159265358979323846, fac=(typ==1||typ==3)?2.:1.;
 double sscale=(typ>=2)?.5:1.;
 for(int j=0;j<n0;j++){
 double t=pi*(x0[j]+part)/2,wt=w0[j]*pi/2*sscale,t2=t*t;
 Tr T=tr(t),Ki[n1],Kl[n2],Pc[n3],Qcd[n3*n4];
 Tr Ti[n1],Tl[n1*n2],Tc[n1*n3],Td[n1*n4]; double ts[n1];
 if(typ<2){
  for(int i=0;i<n1;i++)Ki[i]=tr(t*x1[i]);
  for(int l=0;l<n2;l++)Kl[l]=tr(t*x2[l]);
  for(int m=0;m<n3;m++){Pc[m]=tr(t*x3[m]);for(int h=0;h<n4;h++)Qcd[m*n4+h]=tr(t*x3[m]*x4[h]);}
 }else{
  for(int i=0;i<n1;i++){
   ts[i]=t*(spart+x1[i])/2;Ti[i]=tr(ts[i]);
   for(int l=0;l<n2;l++)Tl[i*n2+l]=tr(ts[i]*x2[l]);
   for(int m=0;m<n3;m++)Tc[i*n3+m]=tr(ts[i]*x3[m]);
   for(int h=0;h<n4;h++)Td[i*n4+h]=tr(ts[i]*x4[h]);
  }
 }
 for(int i=0;i<n1;i++)
 for(int l=0;l<n2;l++)
 for(int m=0;m<n3;m++)
 for(int h=0;h<n4;h++){
  Tr k1,k2,k3,p,q;double ap=t,aq=t,ratio;
  if(typ==0){k1=T;k2=Ki[i];k3=Kl[l];p=Pc[m];q=Qcd[m*n4+h];ratio=t2*x3[m];}
  else if(typ==1){k1=Ki[i];k2=T;k3=Kl[l];p=Pc[m];q=Qcd[m*n4+h];ratio=t2*x3[m];}
  else{
   aq=ts[i];p=T;ratio=aq*aq;
   if(typ==2){k1=Ti[i];k2=Tl[i*n2+l];k3=Tc[i*n3+m];q=Td[i*n4+h];}
   else if(typ==3){k1=Tl[i*n2+l];k2=Ti[i];k3=Tc[i*n3+m];q=Td[i*n4+h];}
   else{k1=Tl[i*n2+l];k2=Tc[i*n3+m];k3=Td[i*n4+h];q=Ti[i];}
  }
  double v=f(k1,k2,k3,p,q,ap,aq,sg)*ratio*wt*w1[i]*w2[l]*w3[m]*w4[h]*fac;
  sum+=v;ab+=fabs(v);
 }}
 double norm=32./pow(2*pi,5);
 out[0]=(double)(norm*sum);out[1]=(double)(norm*ab);
}
```

## Tensor Python harness (print final at full repr precision if rerunning)
```python

import os,ctypes,subprocess,numpy as np
from numpy.polynomial.legendre import leggauss
src=SRC.encode()
asm=subprocess.run(['gcc','-O3','-fPIC','-fno-math-errno','-ffp-contract=off','-x','c','-S','-o','-','-'],input=src,stdout=subprocess.PIPE,check=True).stdout
obj,so=os.memfd_create('obj'),os.memfd_create('so')
paths=[f'/proc/self/fd/{o}' for o in (obj,so)]
subprocess.run(['as','-o',paths[0],'-'],input=asm,pass_fds=(obj,so),check=True)
subprocess.run(['ld','-shared','-o',paths[1],paths[0]],pass_fds=(obj,so),check=True)

lib=ctypes.CDLL(paths[1]);run=lib.run
arr=np.ctypeslib.ndpointer(np.float64,flags='C_CONTIGUOUS')
run.argtypes=[ctypes.c_int]*5+[arr]*10+[ctypes.c_int]*4+[arr]
s=np.zeros((2,2,5,2,2));out=np.empty(2)
for part in (0,1):
 for idx,sg in enumerate((-1,1)):
  for typ in range(5):
   ns=[44,34,34,56,46] if typ<2 else [44,44,34,34,(46 if typ<4 else 34)]
   ys=[leggauss(n) for n in ns];xx=[.5*(v[0]+1) for v in ys];ww=[.5*v[1] for v in ys]
   for sp in range(1 if typ<2 else 2):
    run(*ns,*xx,*ww,typ,sg,part,sp,out);s[part,idx,typ,sp]=out
    print(part,sg,typ,sp,ns,out, 'partial',s.sum(axis=(0,1,2,3)),flush=True)
print('FINAL',s.sum(axis=(0,1,2,3)),flush=True)
```

## Gauss node/weight proof (NumPy binary64 exact comparison)
```python

import numpy as np, mpmath as mp
mp.mp.dps=100; mp.iv.dps=100
iv=mp.iv
def P(n,x):
 a=x*0+1;b=x
 for j in range(1,n):a,b=b,((2*j+1)*x*b-j*a)/(j+1)
 return a,b
def exact(f):
 n,d=float(f).as_integer_ratio();return iv.mpf(n)/iv.mpf(d)
def upper(x):return float(abs(x).b)
for n in (34,44,46,56):
 x,w=np.polynomial.legendre.leggauss(n);xx=(x+1)*.5;ww=w*.5
 dx=dw=lc=0
 for i,p0 in enumerate(x):
  root=mp.findroot(lambda z:P(n,z)[1],(mp.mpf(float(p0))-mp.mpf('1e-7'),mp.mpf(float(p0))+mp.mpf('1e-7')),tol=mp.mpf('1e-95'))
  shift=mp.mpf('1e-65'); ls=mp.nstr(root-shift,99); rs=mp.nstr(root+shift,99)
  ll=P(n,iv.mpf(ls))[1];rr=P(n,iv.mpf(rs))[1]
  assert (ll.b<0<rr.a) or (rr.b<0<ll.a)
  assert float(ls)>lc or i==0;lc=float(rs)
  ri=iv.mpf([ls,rs]);A,B=P(n,ri);dr=n*(A-ri*B)/(1-ri*ri);wi=1/((1-ri*ri)*dr*dr)
  dx=max(dx,upper(exact(xx[i])-(1+ri)/2));dw=max(dw,upper(exact(ww[i])/wi-1))
 print(n,'max abs node err',dx,'max relative weight err',dw,flush=True)
```
