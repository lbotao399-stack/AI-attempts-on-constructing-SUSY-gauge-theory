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
struct Star{int a,b,c,d;array<int,8>x,sg,k;};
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
 int d=atoi(argv[1]),D=d*d;auto points=cloud(d);assert(fegetround()==FE_TONEAREST);
 ifstream f(argv[2]);int n;f>>n;assert(n==176);
 array<int,16> idx;idx.fill(-1);idx[15]=0;idx[0]=1;idx[1]=2;idx[2]=3;
 vector<J> W[4],H[2][3];for(auto &w:W)w.assign(D,unit);for(auto &hh:H)for(auto &h:hh)h.assign(D,unit);
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));
 int ns=0,nm=0,nr=0;Q qp={I(1),I(),I(),I()};
 for(int ix=0;ix<n;ix++){
  Star s;f>>s.a>>s.b>>s.c>>s.d;for(int j=0;j<8;j++)f>>s.x[j]>>s.sg[j]>>s.k[j];
  if(idx[s.b]<0||idx[s.d]<0)continue;
  ns++;for(int k:s.k){assert(abs(k)<=1);nm+=k!=0;}
  if(s.a==s.c&&s.b==s.d){
   vector<J> one;for(auto &q:points)one.push_back(star(s,q,qp));
   for(int i=0;i<d;i++)for(int j=0;j<d;j++)W[idx[s.b]][i*d+j]=sprod(W[idx[s.b]][i*d+j],one[s.a==0?i:j]);
  } else {
   bool rung=s.a!=s.c;if(rung)++nr;else assert(idx[s.b]+1==idx[s.d]);
   auto &Z=rung?W[idx[s.b]]:H[s.a][idx[s.b]];
   for(int i=0;i<d;i++)for(int j=0;j<d;j++)Z[i*d+j]=sprod(Z[i*d+j],star(s,points[i],points[j]));
  }
 }
 assert(ns==40&&nm==6&&nr==4);
 array<vector<J>,2> R;vector<I> basis(D);
 R[0].resize(D);R[1].resize(D);I sq3=root(I(3)),wt=I(1)/I(D);
 for(int i=0;i<d;i++)for(int j=0;j<d;j++){
  I z;for(int p=1;p<4;p++)z=zadd(z,zmul(points[i][p],points[j][p]));
  basis[i*d+j]=zmul(sq3,z);
  for(int l=0;l<2;l++)R[l][i*d+j]=scl(sprod(right(l,points[i][0]),right(l,points[j][0])),l==0?I(1):basis[i*d+j]);
 }
 cout<<setprecision(19);
 for(int col=0;col<2;col++){
  vector<J> v(D),tmp(D),out(D);
  for(int i=0;i<D;i++)v[i]=scl(W[3][i],wt*(col==0?I(1):basis[i]));
  for(int t=2;t>=0;t--){
   fill(tmp.begin(),tmp.end(),J{});fill(out.begin(),out.end(),J{});
   for(int i=0;i<d;i++)for(int j=0;j<d;j++)for(int b=0;b<d;b++)tmp[i*d+j]=sadd(tmp[i*d+j],sprod(H[1][t][j*d+b],v[i*d+b]));
   for(int i=0;i<d;i++)for(int b=0;b<d;b++)for(int j=0;j<d;j++)out[i*d+j]=sadd(out[i*d+j],sprod(H[0][t][i*d+b],tmp[b*d+j]));
   for(int i=0;i<D;i++)v[i]=scl(sprod(W[t][i],out[i]),wt);
  }
  for(int row=0;row<2;row++){
   J z;for(int i=0;i<D;i++)z=sadd(z,sprod(R[row][i],v[i]));
   assert(z[1].a<=0&&z[1].b>=0&&z[4].a<=0&&z[4].b>=0);
   cout<<"{\"atoms\":"<<d<<",\"row_l\":"<<row<<",\"col_l\":"<<col<<",\"all40_stars\":true,\"jets\":[";
   for(int a=0;a<6;a++){if(a)cout<<",";cout<<"["<<z[a].a<<","<<z[a].b<<"]";}cout<<"]}\n";
  }
 }
}
