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
const int N=22; I c[N+1];
array<I,6> F(I g){
 g.a=max((X)0,g.a);g.b=min((X)64,g.b);assert(g.a<=g.b);
 array<I,6> x;
 for(int j=N;j>=0;--j){
  x[0]=x[0]*g+c[j]; x[1]=x[1]*g+c[j]*I(2*j);
  if(j>=1){ x[2]=x[2]*g+c[j]*I(j); x[3]=x[3]*g+c[j]*I(2*j*j); }
  if(j>=2){ x[4]=x[4]*g+c[j]*I(j*(j-1)); x[5]=x[5]*g+c[j]*I(2*j*j*(j-1)); }
 }
 return x;
}
struct K{I a,b;};
K prod(K x,K y){return{x.a*y.a,x.a*y.b+x.b*y.a};}
K add(K x,K y){return{x.a+y.a,x.b+y.b};}
int main(){
 assert(fegetround()==FE_TONEAREST);
 ifstream f("native48_axial_strip_mark_input.txt");int n,m;f>>n>>m;assert(n==89&&m==23);
 vector<I> u(n),w(n),r(n),a(m),b(m);
 for(int i=0;i<n;++i){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 for(int i=0;i<m;++i){a[i]=read(f);b[i]=read(f);}
 c[0]=I(1);for(int j=1;j<=N;++j)c[j]=c[j-1]/I(4*j*(j+1));
 vector<vector<K>> q(8,vector<K>(n,K{I(1),I(0)}));
 for(int i=0;i<8;++i){int d;f>>d;for(int j=0;j<d;++j){
  int h,z;f>>h>>z;for(int x=0;x<n;++x){
    auto v=F(I(h*h+1)+I(2*h*z)*u[x]);q[i][x]=prod(q[i][x],K{v[0],v[1]});
  }
 }}
 vector<K> v(n),t(n);
 for(int j=0;j<n;++j)v[j]=prod(K{w[j],I(0)},q[0][j]);
 for(int l=0;l<7;++l){
  int h1,s1,t1,h2,s2,t2;f>>h1>>s1>>t1>>h2>>s2>>t2;
  if(l==3) assert(h1==4&&s1==-1&&t1==1);
  vector<K> R(n),S(n);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   K aa{},bb{};
   for(int k=0;k<m;++k){
    I dot=u[i]*u[j]+r[i]*r[j]*a[k];
    I z1=I(2*h1)*(I(s1)*u[i]+I(t1)*u[j]),z2=I(2*h2)*(I(s2)*u[i]+I(t2)*u[j]);
    I e1=I(2*s1*t1)*dot,e2=I(2*s2*t2)*dot;
    auto f1=F(I(h1*h1+2)+z1+e1),f2=F(I(h2*h2+2)+z2+e2);
    K w0{f1[0],f1[1]},w1{f2[0],f2[1]}, wt{b[k],I(0)};
    aa=add(aa,prod(wt,prod(w0,w1)));
    if(l==3){
     I ds=I(-2*s1)*(I(h1)*u[i]+I(t1)*dot);
     I ds2=(I(4)/I(3))*(I(h1*h1)*(I(1)-sq(u[i]))+I(2*h1*t1)*(u[j]-u[i]*dot)+I(1)-sq(dot));
     K sv{f1[2]*ds+f1[4]*ds2,f1[3]*ds+f1[5]*ds2};
     bb=add(bb,prod(wt,prod(sv,w1)));
    }
   }
   R[j]=add(R[j],prod(v[i],aa));
   S[j]=add(S[j],add(prod(t[i],aa),prod(v[i],bb)));
  }
  for(int j=0;j<n;++j){K wq=prod(K{w[j],I(0)},q[l+1][j]);v[j]=prod(R[j],wq);t[j]=prod(S[j],wq);}
 }
 K z{},d{};for(int j=0;j<n;++j){z=add(z,v[j]);d=add(d,t[j]);}
 I o=d.a/z.a;I k=(d.b-o*z.b)/z.a;
 cout<<setprecision(numeric_limits<X>::max_digits10);
 auto show=[&](I a){cout<<"["<<down(a.a)<<","<<up(a.b)<<"]";};
 cout<<"{\"radial_degree\":22,\"quadrature\":[89,23],\"Z\":";show(z.a);
 cout<<",\"Zk\":";show(z.b);cout<<",\"Q\":";show(d.a);cout<<",\"Qk\":";show(d.b);
 cout<<",\"hessian_truncated\":";show(o);cout<<",\"mixed_truncated\":";show(k);cout<<"}\n";
}
