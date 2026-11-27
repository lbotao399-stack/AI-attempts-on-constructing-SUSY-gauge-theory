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
using V=vector<I>;
struct K{I a,b;};
K prod(K u,K v){return{u.a*v.a,u.a*v.b+u.b*v.a};}
K add(K u,K v){return{u.a+v.a,u.b+v.b};}
K mul(K u,I v){return{u.a*v,u.b*v};}
long long bin(int n,int k){if(k<0||k>n)return 0;long long z=1;for(int i=1;i<=k;i++)z=z*(n+1-i)/i;return z;}
vector<I> ipow(I v,int n){vector<I> r(n+1,I(1));for(int h=1;h<=n;h++)r[h]=r[h-1]*v;return r;}
K F(I x) {I a(1);K s{I(1),I(0)};for(int j=1;j<=18;j++){a=a*x/I(4*j*(j+1));s=add(s,{a,I(2*j)*a});}return s;}
int main(int argc,char**argv){
 assert(argc==2&&fegetround()==FE_TONEAREST);ifstream in(argv[1]);int P;in>>P;assert(P==60);
 V u(P),w(P),h(31);vector<vector<I>> U(P);vector<K> unary(P);
 vector<vector<K>> rv(P,vector<K>(17));
 for(int i=0;i<P;i++){u[i]=read(in);w[i]=read(in);U[i]=ipow(u[i],16);K f=F(I(50)+I(14)*u[i]);unary[i]=prod(prod(f,f),f);}
 h[0]=I(1);for(int j=0;j<30;j++)h[j+1]=h[j]*I(2*j+3)/I(2*(j+1)*(j+2)*(j+3));
 for(int i=0;i<P;i++){
  auto a=ipow(I(38)+I(12)*u[i],30);
  auto b=ipow(I(12)+I(2)*u[i],16);
  auto c=ipow(I(4)*(I(1)-sq(u[i])),8);
  for(int d=0;d<=16;d++)for(int p=0;p<=d;p+=2){
   K sh{};for(int j=d;j<=30;j++){I h0=h[j]*I(bin(j,d))*a[j-d];sh=add(sh,{h0,I(2*j)*h0});}
   for(int e=0;e<=p/2;e++){
    int m=d-p+2*e;
    I s=I(bin(d,p)*bin(p/2,e)*(e%2?-1:1))*b[d-p]*c[p/2]/I(p+1);
    rv[i][m]=add(rv[i][m],mul(sh,s));
   }
  }
 }
 vector<vector<K>> G(P,vector<K>(P));
 for(int i=0;i<P;i++)for(int j=0;j<P;j++){
  auto a=ipow(I(38)+I(12)*(u[i]+u[j])+I(2)*u[i]*u[j],18);
  auto b=ipow(I(4)*(I(1)-sq(u[i]))*(I(1)-sq(u[j])),9);
  I f(1);for(int d=0;d<=18;d++){
   if(d) f=f/I(4*d*(d+1));
   for(int p=0;p<=d;p+=2){I t=f*I(bin(d,p))*a[d-p]*b[p/2]/I(p+1);G[i][j]=add(G[i][j],{t,I(2*d)*t});}
  }
 }
 const int D=17*17; vector<vector<K>> R(D,vector<K>(P)),Q(D,vector<K>(P));
 for(int m=0;m<17;m++)for(int a=0;a<17;a++)for(int i=0;i<P;i++)R[17*m+a][i]=mul(prod(rv[i][m],unary[i]),U[i][a]*w[i]);
 for(int m=0;m<D;m++)for(int j=0;j<P;j++)for(int i=0;i<P;i++)Q[m][j]=add(Q[m][j],prod(R[m][i],G[i][j]));
 K z00{};for(int j=0;j<P;j++)z00=add(z00,prod(Q[0][j],R[0][j]));
 // Raw signed enclosures standardized by approximate/truncated Z00 and enlarged for analytic omitted terms.
 assert(z00.a.a>0);
 cout<<setprecision(18);
 cerr<<setprecision(18)<<z00.a.a<<" "<<z00.a.b<<" "<<z00.b.a<<" "<<z00.b.b<<endl;
 cout<<"m_t,m_s,a_t,a_s,lo,hi,dk_lo,dk_hi\n";
 for(int i=0;i<D;i++)for(int j=0;j<D;j++){
  K z{};for(int n=0;n<P;n++)z=add(z,prod(Q[i][n],R[j][n]));
  I y=z.a/z00.a,k=z.b/z00.a;
  cout<<i/17<<","<<j/17<<","<<i%17<<","<<j%17<<","<<y.a<<","<<y.b<<","<<k.a<<","<<k.b<<"\n";
 }
}
