#include <mpfr.h>
#include <cmath>
#include <limits>
#include <algorithm>
#include <array>
#include <cstdio>
struct I {double l,h;};
I c(double x){return{x,x};}
double dn(double x){return std::nextafter(x,-std::numeric_limits<double>::infinity());}
double up(double x){return std::nextafter(x,std::numeric_limits<double>::infinity());}
I a(I x,I y){return{dn(x.l+y.l),up(x.h+y.h)};}
I neg(I x){return{-x.h,-x.l};}
I sub(I x,I y){return a(x,neg(y));}
I mul(I x,I y){std::array<double,4> t={x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h}; return{dn(*std::min_element(t.begin(),t.end())),up(*std::max_element(t.begin(),t.end()))};}
I divi(I x,I y){if(y.l<=0)std::abort(); return mul(x,{dn(1/y.h),up(1/y.l)});}
I sq(I x){if(x.l<0 && x.h>0)return {0.,up(std::max(x.l*x.l,x.h*x.h))};return mul(x,x);}
double fn(double x,int(*f)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t),mpfr_rnd_t d){mpfr_t v;mpfr_init2(v,100);mpfr_set_d(v,x,MPFR_RNDN);f(v,v,d);double y=mpfr_get_d(v,d);mpfr_clear(v);return y;}
I mono(I x,int(*f)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t)){return{fn(x.l,f,MPFR_RNDD),fn(x.h,f,MPFR_RNDU)};}
I sn(I x){return mono(x,mpfr_sin);}
I cs(I x){return{fn(x.h,mpfr_cos,MPFR_RNDD),fn(x.l,mpfr_cos,MPFR_RNDU)};}
int main(){
 const int n=1<<18;
 I t=mul(c(2),mono(divi(c(1),c(480)),mpfr_asin)),j0=c(0),j1=c(0),j2=c(0);
 for(int i=0;i<255*n/256;i++){
  I v{double(i)/n,double(i+1)/n}, tv=mul(t,v),s=sn(tv),co=cs(tv);
  I p=divi(s,t),p1=co,p2=neg(mul(t,s));
  I h=mul(c(230400),mul(sn(mul(mul(c(.5),t),a(c(1),v))),sn(mul(mul(c(.5),t),sub(c(1),v)))));
  I hp=neg(mul(c(115200),mul(t,s))), hpp=neg(mul(c(115200),mul(sq(t),co)));
  I inv=divi(c(1),h), f=mono(neg(inv),mpfr_exp), l1=mul(hp,sq(inv));
  I l2=mul(sq(inv),sub(hpp,mul(c(2),mul(sq(hp),inv))));
  I y=mul(f,p), y1=mul(f,a(p1,mul(p,l1))), y2=mul(f,a(a(p2,mul(c(2),mul(p1,l1))),mul(p,a(l2,sq(l1)))));
  j0=a(j0,mul(c(1./n),sq(y)));j1=a(j1,mul(c(1./n),sq(y1)));j2=a(j2,mul(c(1./n),sq(y2)));
 }
 j0=a(j0,{0,0x1p-78});j1=a(j1,{0,0x1p-78});j2=a(j2,{0,0x1p-78});
 I t2=sq(t),t4=sq(t2), B=divi(j1,j0), E=divi(j2,j0), k=divi(sub(B,t2),c(6));
 I R=sub(sub(a(sub(divi(mul(c(7),t4),c(360)),divi(mul(B,t2),c(36))),divi(E,c(120))),divi(sq(k),c(2))),divi(mul(k,t2),c(12)));
 I H=a(a(R,divi(sq(k),c(2))),divi(mul(k,t2),c(12))); printf("k_theta2 [%a,%a], B_theta4 [%a,%a]\n",k.l,k.h,H.l,H.h);
 printf("quartic [%a,%a], [%.14g, %.14g]\n",R.l,R.h,R.l,R.h);
}
