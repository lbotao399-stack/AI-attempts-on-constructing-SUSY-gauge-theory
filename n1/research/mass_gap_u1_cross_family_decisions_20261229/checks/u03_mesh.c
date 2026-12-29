/* own check: antiperiodic four-mesh p=q(k+1/2), transfer q e_a, box |m_i|<N.
 w : Weyl loop numerator from my own trace  2m1(m+e)1 - m.(m+e)  (NOT their B_a)
 B : their B_a/(4 C_A)
 t : scalar loop (2m1+d)^2 ; g : 1/(m^2|m+e|^2) (paramagnetic)
 s : mass integrand 2+4 w0^2 over r^4 */
#include <stdio.h>
#include <math.h>
int main(void){
 double pw=0,pB=0,pt=0,pg=0,ps=0; const double pi=acos(-1.0);
 for(int N=4;N<=64;N*=2){
  double W=0,B=0,T=0,G=0,S=0;
  for(int a=-N;a<N;a++)for(int b=-N;b<N;b++){double m0=a+.5,m1=b+.5,sW=0,sB=0,sT=0,sG=0,sS=0;
   for(int c=-N;c<0;c++)for(int d=-N;d<0;d++){double m2=c+.5,m3=d+.5;
    double r=m0*m0+m1*m1+m2*m2+m3*m3, r0=r+2*m0+1, r1=r+2*m1+1;
    double w0=(2*m1*m1-(r+m0))/(r*r0), w1=(2*m1*(m1+1)-(r+m1))/(r*r1);
    double b0=(4*m1*m1+1)/(2*r*r0), b1=(4*m1*m1+1+4*m1)/(2*r*r1);
    double t0=4*m1*m1/(r*r0), t1=(2*m1+1)*(2*m1+1)/(r*r1);
    sW+=w0-w1; sB+=b0-b1; sT+=t0-t1; sG+=1/(r*r0); sS+=(2+4*m0*m0/r)/(r*r);}
   W+=4*sW;B+=4*sB;T+=4*sT;G+=4*sG;S+=4*sS;}
  if(N>4){double u=2*pi*pi*log(2.0);
   double w=(W-pw)/u,bb=(B-pB)/u,t=(T-pt)/u,g=(G-pg)/u,s=(S-ps)/u;
   printf("N %3d->%3d mean w %.6f B %.6f t %.6f g %.6f mass %.6f | matter %.7f gauge %.7f mass %.7f\n",N/2,N,w,bb,t,g,s,
     2/(pi*pi)*w,-(2/(pi*pi))*(2*g+t/2),8*s/(8*pi*pi));}
  pw=W;pB=B;pt=T;pg=G;ps=S;}
 printf("targets: 1/3 1/3 -1/3 1 3 | 2/(3pi^2)=%.7f -11/(3pi^2)=%.7f 3/pi^2=%.7f\n",2/(3*pi*pi),-11/(3*pi*pi),3/(pi*pi));
 return 0;}
