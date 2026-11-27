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
using J=array<I,6>;
using Q=array<I,4>;
bool zero(I x){return x.a==0&&x.b==0;}
I zadd(I a,I b){if(zero(a))return b;if(zero(b))return a;return a+b;}
I zmul(I a,I b){if(zero(a)||zero(b))return I();return a*b;}
J sadd(J a,J b){for(int j=0;j<6;j++)a[j]=zadd(a[j],b[j]);return a;}
J sprod(const J &a,const J &b){J z;for(int i=0;i<6;i++)if(!zero(a[i]))for(int j=0;j<6;j++)if(!zero(b[j])&&i/3+j/3<2&&i%3+j%3<3)z[i+j]=zadd(z[i+j],a[i]*b[j]);return z;}
J scl(J a,I b){for(auto &x:a)x=zmul(x,b);return a;}
J unit={I(1),I(),I(),I(),I(),I()};
I c[25];
J radial(I g){
 g.a=max((X)0,g.a);g.b=min((X)64,g.b);assert(g.a<=g.b);
 J z;
 for(int j=24;j>=0;j--){
  for(int p=0;p<3;p++)if(j>=p){
   int t=p==0?1:p==1?j:j*(j-1);
   z[p]=zadd(zmul(z[p],g),I(t)*c[j]);
   z[p+3]=zadd(zmul(z[p+3],g),I(2*j*t)*c[j]);
  }
 }
 for(auto &x:z)x=x+I(-1e-18,1e-18);
 return z;
}
struct Star{int side;array<int,8>x,sg,k;};
Q rot(const Q&q){return {I(-1)*q[1],q[0],I(-1)*q[3],q[2]};}
J star(Star const& f,Q const&a,Q const&b){
 Q aa{},bb{},cc{},e={I(1),I(),I(),I()};
 bool marked=false;
 for(int j=0;j<8;j++){
  const Q &q=f.x[j]==0?a:f.x[j]==1?b:e;
  int s=f.sg[j],t=f.k[j];Q r=rot(q);
  for(int h=0;h<4;h++){aa[h]=zadd(aa[h],zmul(I(s),q[h]));
   if(t){bb[h]=zadd(bb[h],zmul(I(s*t),r[h]));cc[h]=zadd(cc[h],zmul(I(-s*t*t),q[h]));marked=true;}
  }
 }
 I g,g1,g2;
 for(int h=0;h<4;h++){
  g=zadd(g,sq(aa[h]));
  if(marked){g1=zadd(g1,I(2)*zmul(aa[h],bb[h]));g2=zadd(g2,zadd(sq(bb[h]),zmul(aa[h],cc[h])));}
 }
 J F=radial(g);
 return {F[0],zmul(F[1],g1),zadd(zmul(F[1],g2),I(.5)*zmul(F[2],sq(g1))),
         F[3],zmul(F[4],g1),zadd(zmul(F[4],g2),I(.5)*zmul(F[5],sq(g1)))};
}
vector<Q> cloud(int d){
 vector<Q> z;
 for(int i=0;i<4;i++)for(int s:{-1,1}){Q q={};q[i]=I(s);z.push_back(q);}
 if(d==48){I x=root(I(1)/I(2));for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int s:{-1,1})for(int t:{-1,1}){Q q{};q[i]=I(s)*x;q[j]=I(t)*x;z.push_back(q);}}
 for(int k=0;k<16;k++){Q q;for(int i=0;i<4;i++)q[i]=I(k>>i&1?.5:-.5);z.push_back(q);}
 if(d==120){
  I g=root(I(5));I p[]={I(),I(.5),(I(1)+g)/I(4),(g-I(1))/I(4)};
  array<int,4> ord={0,1,2,3};do{
   int inv=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)inv+=ord[i]>ord[j];if(inv%2)continue;
   for(int b=0;b<8;b++){Q q;for(int i=0;i<4;i++)q[i]=ord[i]?I((b>>(ord[i]-1)&1)?-1:1)*p[ord[i]]:I();z.push_back(q);}
  }while(next_permutation(ord.begin(),ord.end()));
 }
 assert((int)z.size()==d);return z;
}
vector<I> pw(I a,int n){vector<I> r(n+1,I(1));for(int i=1;i<=n;i++)r[i]=r[i-1]*a;return r;}
long long bin(int n,int k){long long z=1;for(int i=1;i<=k;i++)z=z*(n+1-i)/i;return z;}
J right(int l,I v){
 auto A=pw(I(38)+I(12)*v,30),B=pw(I(1)-sq(v),8);I h(1);J z;
 for(int j=0;j<=30;j++){
  if(j>0)h=h*I(2*j+1)/I(2*j*(j+1)*(j+2));
  for(int p=l;p<=min(j,16);p+=2){
   I de=h*I((1LL<<p)*bin(j,p))*A[j-p]*B[(p-l)/2]/I(p+l+1);
   z[0]=z[0]+de;z[3]=z[3]+I(2*j)*de;
  }
 }
 z[0]=z[0]+I(-1e-18,1e-18);z[3]=z[3]+I(-6e-17,6e-17);return z;
}
int main(int argc,char**argv){
 assert(argc==3&&fegetround()==FE_TONEAREST);
 ifstream nf(argv[1]);int d;nf>>d;assert(d==720);
 vector<Q> points(d);vector<I> weights(d);I g=root(I(5)),h=root(I(2));
 for(int j=0;j<d;j++){
  int kind;nf>>kind;
  for(int i=0;i<4;i++){int a,b;nf>>a>>b;points[j][i]=(!a&&!b)?I():(I(a)+I(b)*g)*(kind?h/I(32):I(1)/I(4));}
  weights[j]=kind?I(2)/I(1575):I(1)/I(504);
 }
 ifstream f(argv[2]);int n;f>>n;assert(n==14);vector<Star> raw;
 for(int j=0;j<n;j++){
  Star s;f>>s.side;for(int r=0;r<8;r++)f>>s.x[r]>>s.sg[r]>>s.k[r];raw.push_back(s);
 }
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));
 Q q0={I(1),I(),I(),I()};
 cout<<setprecision(19);
 for(int mask:{1,2,3}){
  vector<J> U[2]={vector<J>(d,unit),vector<J>(d,unit)};
  vector<Star> sh;
  int marks=0,free_marks[2]={0,0};
  for(Star s:raw){
   bool v[2]={false,false};
   for(int r=0;r<8;r++){
    int a=s.x[r];if(a<2)v[a]=true;
    if(!(mask>>s.side&1))s.k[r]=0;
    marks+=s.k[r]!=0;if(a<2)free_marks[a]+=s.k[r]!=0;
   }
   if(v[0]&&v[1])sh.push_back(s);
   else{
    int a=v[1]?1:0;
    for(int i=0;i<d;i++)U[a][i]=sprod(U[a][i],a==0?star(s,points[i],q0):star(s,q0,points[i]));
   }
  }
  assert(sh.size()==2);
  J v;
  for(int a=0;a<d;a++)for(int b=0;b<d;b++){
   J z=sprod(U[0][a],U[1][b]);
   for(auto &s:sh)z=sprod(z,star(s,points[a],points[b]));
   v=sadd(v,scl(z,weights[a]*weights[b]));
  }
  assert(v[1].a<=0&&v[1].b>=0&&v[4].a<=0&&v[4].b>=0);
  cout<<"{\"mask\":"<<mask<<",\"native_near_pair_factors\":14,\"marks\":"<<marks<<",\"free_marks\":["<<free_marks[0]<<","<<free_marks[1]<<"],\"jets\":[";
  for(int a=0;a<6;a++){if(a)cout<<",";cout<<"["<<v[a].a<<","<<v[a].b<<"]";}cout<<"]}"<<endl;
 }
}
