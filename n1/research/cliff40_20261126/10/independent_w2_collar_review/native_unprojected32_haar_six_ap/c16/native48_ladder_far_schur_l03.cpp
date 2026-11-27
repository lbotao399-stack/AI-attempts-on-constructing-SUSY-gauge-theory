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
#include <utility>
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
 int n=a.n;assert(b.n==n&&n<=966);M c(n);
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
struct I{double a,b;I(double t=0):a(t),b(t){}I(double x,double y):a(x),b(y){}};
I operator+(I x,I y){return{DOWN(x.a+y.a),UP(x.b+y.b)};}
I operator-(I x,I y){return{DOWN(x.a-y.b),UP(x.b-y.a)};}
I operator*(I x,I y){array<double,4> a={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};return{DOWN(*min_element(a.begin(),a.end())),UP(*max_element(a.begin(),a.end()))};}
I operator/(I x,I y){assert(y.a>0);return x*I(DOWN(1/y.b),UP(1/y.a));}
struct K{I a,b;K(double x=0):a(x),b(){}K(I u,I v):a(u),b(v){}};
K operator+(K x,K y){return{x.a+y.a,x.b+y.b};}
K operator-(K x,K y){return{x.a-y.a,x.b-y.b};}
K operator*(K x,K y){return{x.a*y.a,x.a*y.b+x.b*y.a};}
K operator/(K x,K y){I a=x.a/y.a;return {a,(x.b-a*y.b)/y.a};}
I rd(M const&m,int z){return I(DOWN(m.m[z]-m.r[z]),UP(m.m[z]+m.r[z]));}
K rd(D const&d,int z){return K(rd(d.m,z),rd(d.k,z));}
void wr(M &M0,int pos,I a){double x=(a.a+a.b)*.5;M0.m[pos]=x;M0.r[pos]=UP(max(x-a.a,a.b-x));}
void wr(D &A,int t,K a){wr(A.m,t,a.a);wr(A.k,t,a.b);}
using KV=vector<K>;
struct SD{
 int n;
 KV u,v;
 D E;
 I lk;
 SD(int nn):n(nn),u(nn),v(nn),E(nn),lk(){}
};
SD join(const SD&X,const SD&Y){
 int n=X.n;assert(n==Y.n);SD Z(n);
 K a(1);for(int j=0;j<n;j++)a=a+X.u[j]*Y.v[j];
 assert(a.a.a>0);
 KV r(n),s(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  r[i]=r[i]+rd(X.E,i*n+j)*Y.v[j];
  s[j]=s[j]+X.u[i]*rd(Y.E,i*n+j);
 }
 M m(1); // Forces no dependency on vendor BLAS, interval products use earlier reference kernel.
 auto P=dp(X.E,Y.E);
 for(int i=0;i<n;i++){
  Z.u[i]=Y.u[i]+s[i]/a;
  Z.v[i]=X.v[i]+r[i]/a;
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  int p=i*n+j;
  wr(Z.E,p,(rd(P,p)-r[i]*s[j]/a)/a);
 }
 Z.lk=X.lk+Y.lk+a.b/a.a;
 return Z;
}
int main(int argc,char**argv){
 assert(argc==4&&fegetround()==FE_TONEAREST);
 constexpr int n=966,rest=965;KV raw(n*n);
 ifstream f(argv[1],ios::binary);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  double cb[4];f.read((char*)cb,sizeof(cb));assert(f);
  double e=4e-10,d=5e-8;if(i>=289||j>=289){e*=3;d*=3;}if(i>=545||j>=545){e*=(7./3.);d*=(7./3.);}
  raw[i*n+j]=K(I(DOWN(cb[0]-e),UP(cb[1]+e)),I(DOWN(cb[2]-d),UP(cb[3]+d)));
 }
 assert(f.peek()==EOF);
 auto a=raw[0];SD A(rest);A.lk=a.b/a.a;
 for(int i=0;i<rest;i++){A.u[i]=raw[i+1]/a;A.v[i]=raw[(i+1)*n]/a;}
 for(int i=0;i<rest;i++)for(int j=0;j<rest;j++)wr(A.E,i*rest+j,raw[(i+1)*n+j+1]/a-A.v[i]*A.u[j]);
 auto AA=join(A,A);auto AAAA=join(AA,AA);auto A8=join(AAAA,AAAA);auto A12=join(A8,AAAA);
 ofstream o(argv[2],ios::binary),p(argv[3]);
 for(int i=0;i<rest;i++)for(int j=0;j<rest;j++){
  auto a=rd(A12.E,i*rest+j);auto k=a.b+A12.lk*a.a;
  double x[4]={a.a.a,a.a.b,k.a,k.b};o.write((char*)x,sizeof(x));
 }
 p<<setprecision(17)<<A12.lk.a<<","<<A12.lk.b<<endl;
 for(int i=0;i<rest;i++){K u=A12.u[i],v=A12.v[i];p<<i+1<<","<<u.a.a<<","<<u.a.b<<","<<u.b.a<<","<<u.b.b<<","<<v.a.a<<","<<v.a.b<<","<<v.b.a<<","<<v.b.b<<endl;}
}
