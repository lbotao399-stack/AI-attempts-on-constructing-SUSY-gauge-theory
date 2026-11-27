#include <iostream>
#include <iomanip>
#include <fstream>
#include <array>
#include <vector>
#include <algorithm>
#include <cmath>
#include <cassert>
#include <limits>
#include <cfenv>
#include <chrono>
using namespace std;
using V=vector<double>;
double UP(double x){return nextafter(x,INFINITY);}
double DOWN(double x){return nextafter(x,-INFINITY);}
struct M{int n;V m,r;M(int d):n(d),m(d*d),r(d*d){}};
// Intentional simple kernel: n individually rounded products, n additions per entry, no FMA/fast-math.
V mm(int n,const V &a,const V &b){
 V c(n*n);
 for(int i=0;i<n;i++)for(int t=0;t<n;t++){
  double z=a[i*n+t];
  for(int j=0;j<n;j++)c[i*n+j]+=z*b[t*n+j];
 }
 return c;
}
M mp(M const &a,M const &b){
 int n=a.n;assert(b.n==n&&n<=545);M c(n);
 c.m=mm(n,a.m,b.m);
 V aa(n*n),bb(n*n),B(n*n);
 for(int i=0;i<n*n;i++){aa[i]=abs(a.m[i]);bb[i]=abs(b.m[i]);B[i]=UP(bb[i]+b.r[i]);}
 auto e=mm(n,a.r,B),f=mm(n,aa,b.r),g=mm(n,aa,bb);
 // gamma_{2n} < 2e-12. Nonnegative bounds are evaluated through the same dot kernel.
 // 1e-295 safely covers <1100 possible subnormal rounding errors, before (1+g).
 for(int i=0;i<n*n;i++){
  double r0=UP(UP(e[i]+f[i])+UP(2e-12*g[i]));
  c.r[i]=UP(UP(r0*(1.+4e-12))+1e-295);
  assert(isfinite(c.m[i])&&isfinite(c.r[i]));
 }
 return c;
}
M add(M const&a,M const&b){
 M c(a.n);assert(a.n==b.n);
 for(int i=0;i<a.n*a.n;i++){
  c.m[i]=a.m[i]+b.m[i];
  c.r[i]=UP(UP(a.r[i]+b.r[i])+UP(2e-16*UP(abs(a.m[i])+abs(b.m[i]))));
 }
 return c;
}
struct D{M m,k;D(int d):m(d),k(d){}D(M m_,M k_):m(move(m_)),k(move(k_)){} };
D dp(D const&a,D const&b){return D(mp(a.m,b.m),add(mp(a.k,b.m),mp(a.m,b.k)));}
D sum(D const&a,D const&b){return D(add(a.m,b.m),add(a.k,b.k));}
array<double,2> trace(M const&b){
 double l=0,h=0;
 for(int i=0;i<b.n;i++){int j=i*(b.n+1);l=DOWN(l+DOWN(b.m[j]-b.r[j]));h=UP(h+UP(b.m[j]+b.r[j]));}
 return {l,h};
}
array<double,2> divpos(array<double,2> x,array<double,2> y){assert(x[0]>0&&y[0]>0);return{DOWN(x[0]/y[1]),UP(x[1]/y[0])};}
array<double,2> diff(array<double,2> x,array<double,2> y){return{DOWN(x[0]-y[1]),UP(x[1]-y[0])};}
array<double,2> scale(array<double,2>x,array<double,2>y){assert(x[0]>=0&&y[0]>=0);return{DOWN(x[0]*y[0]),UP(x[1]*y[1])};}
array<double,2> divsign(array<double,2>x,array<double,2>y){assert(y[0]>0);return {DOWN(x[0]/(x[0]>=0?y[1]:y[0])),UP(x[1]/(x[1]>=0?y[0]:y[1]))};}
void put(array<double,2>x){cout<<"["<<x[0]<<","<<x[1]<<"]";}
int main(int argc,char**argv){
 assert(argc==2&&fegetround()==FE_TONEAREST);
 ifstream f(argv[1],ios::binary);
 const int n=545,n0=289;
 D B(n),B0(n0),E(n),U(n);
 double cb[4];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  f.read((char*)cb,4*sizeof(double));assert(f);
  bool l0=i<n0&&j<n0;
  for(int a=0;a<2;a++){
   double pad=(a?5e-8:4e-10)*(l0?1:3);
   double lo=DOWN(cb[2*a]-pad),hi=UP(cb[2*a+1]+pad);
   assert(lo<=hi);
   M &z=a?B.k:B.m;
   z.m[i*n+j]=(lo+hi)/2;
   z.r[i*n+j]=UP(max(z.m[i*n+j]-lo,hi-z.m[i*n+j]));
   M &dest=l0?(a?U.k:U.m):(a?E.k:E.m);dest.m[i*n+j]=z.m[i*n+j];dest.r[i*n+j]=z.r[i*n+j];
   if(l0){
    M &p=a?B0.k:B0.m;
    p.m[i*n0+j]=z.m[i*n+j];p.r[i*n0+j]=z.r[i*n+j];
   }
  }
 }
 assert(f.peek()==EOF);
 auto run=[](D const&z){auto z2=dp(z,z);auto z4=dp(z2,z2);auto z8=dp(z4,z4);return dp(z8,z4);};
 auto t=chrono::steady_clock::now();auto A=run(B),X=run(B0);
 auto Z=trace(A.m),Z0=trace(X.m),K=divpos(trace(A.k),Z),K0=divpos(trace(X.k),Z0);
 ofstream o("native48_ladder_far_power12.bin",ios::binary);
 for(int e=0;e<n*n;e++){double x[4]={DOWN(A.m.m[e]-A.m.r[e]),UP(A.m.m[e]+A.m.r[e]),DOWN(A.k.m[e]-A.k.r[e]),UP(A.k.m[e]+A.k.r[e])};o.write((char*)x,sizeof(x));}
}
