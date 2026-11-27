#include <iostream>
#include <iomanip>
#include <fstream>
#include <vector>
#include <array>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cfenv>
#include <limits>
using namespace std;
typedef long double X;
const X inf=numeric_limits<X>::infinity();
X down(X x){return nextafterl(x,-inf);}
X up(X x){return nextafterl(x,inf);}
struct I{X a,b;I(X x=0):a(x),b(x){} I(X x,X y):a(x),b(y){}};
I operator+(I x,I y){return {down(x.a+y.a),up(x.b+y.b)};}
I operator-(I x,I y){return {down(x.a-y.b),up(x.b-y.a)};}
I operator*(I x,I y){array<X,4> a={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};return {down(*min_element(a.begin(),a.end())),up(*max_element(a.begin(),a.end()))};}
I operator/(I x,I y){assert(y.a>0);return x*I(down(1/y.b),up(1/y.a));}
I sq(I x){return x.a<=0&&x.b>=0 ? I(0,up(max(x.a*x.a,x.b*x.b))) : I(down(min(x.a*x.a,x.b*x.b)),up(max(x.a*x.a,x.b*x.b)));}
I root(I x){assert(x.b>=0);X lo=max((X)0,down(sqrtl(max((X)0,x.a)))),hi=up(sqrtl(x.b));while(up(lo*lo)>x.a&&lo>0)lo=down(lo);while(down(hi*hi)<x.b)hi=up(hi);return {lo,hi};}
I read(ifstream &f){X x,y;f>>x>>y;assert(f.good());return {down(x),up(y)};}
I c[17];
array<I,2> F(I g){
 g.a=max((X)0,g.a);g.b=min((X)64,g.b);assert(g.a<=g.b);
 I v=c[16],d=c[16]*I(16);
 for(int j=15;j>=0;--j){
  v=v*g+c[j];
  if(j)d=d*g+c[j]*I(j);
 }
 return {v,d};
}
int main(){
 assert(fegetround()==FE_TONEAREST);
 ifstream f("native48_axial_strip_input.txt");int n,m;f>>n>>m;assert(n==65&&m==17);
 vector<I> u(n),w(n),r(n),a(m),b(m);
 for(int i=0;i<n;++i){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 for(int i=0;i<m;++i){a[i]=read(f);b[i]=read(f);}
 c[0]=I(1);for(int j=1;j<=16;++j)c[j]=c[j-1]/I(4*j*(j+1));
 vector<vector<I>> q(8,vector<I>(n,I(1)));
 for(int i=0;i<8;++i){int d;f>>d;for(int j=0;j<d;++j){
  int h,z;f>>h>>z;for(int x=0;x<n;++x)q[i][x]=q[i][x]*F(I(h*h+1)+I(2*h*z)*u[x])[0];
 }}
 vector<I> v(n),t(n);
 for(int j=0;j<n;++j)v[j]=w[j]*q[0][j];
 for(int l=0;l<7;++l){
  int h1,s1,t1,h2,s2,t2;f>>h1>>s1>>t1>>h2>>s2>>t2;
  vector<I> R(n),S(n);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   I aa(0),bb(0);
   for(int k=0;k<m;++k){
    I dot=u[i]*u[j]+r[i]*r[j]*a[k];
    I z1=I(2*h1)*(I(s1)*u[i]+I(t1)*u[j]),z2=I(2*h2)*(I(s2)*u[i]+I(t2)*u[j]);
    I e1=I(2*s1*t1)*dot,e2=I(2*s2*t2)*dot;
    auto f1=F(I(h1*h1+2)+z1+e1), f2=F(I(h2*h2+2)+z2+e2);
    aa=aa+b[k]*f1[0]*f2[0];
    if(l==3)bb=bb+b[k]*(f1[1]*(I(4)+z1+I(2)*e1)*f2[0]+f1[0]*f2[1]*(I(4)+z2+I(2)*e2));
   }
   R[j]=R[j]+v[i]*aa;
   S[j]=S[j]+t[i]*aa+v[i]*bb;
  }
  for(int j=0;j<n;++j){v[j]=R[j]*w[j]*q[l+1][j];t[j]=S[j]*w[j]*q[l+1][j];}
 }
 I z(0),d(0);for(int j=0;j<n;++j){z=z+v[j];d=d+t[j];}
 I o=d/z;
 cout<<setprecision(numeric_limits<X>::max_digits10);
 // Widen print by one ulp to cover emitted decimal rounding.
 cout<<"{\"radial_degree\":16,\"quadrature\":[65,17],\"Z\":["<<down(z.a)<<","<<up(z.b)<<"],\"score_truncated\":["<<down(o.a)<<","<<up(o.b)<<"]}\n";
}
