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
 assert(argc==3&&fegetround()==FE_TONEAREST);ifstream in(argv[1]);int P;in>>P;assert(P==60);
 V u(P),w(P),h(31);vector<vector<I>> U(P);vector<K> unary(P);
 constexpr int L=4;
 vector<vector<K>> rv[L];
 for(int l=0;l<L;l++)rv[l]=vector<vector<K>>(P,vector<K>(17-l));
 for(int i=0;i<P;i++){u[i]=read(in);w[i]=read(in);U[i]=ipow(u[i],16);K f=F(I(50)+I(14)*u[i]);unary[i]=prod(prod(f,f),f);}
 h[0]=I(1);for(int j=0;j<30;j++)h[j+1]=h[j]*I(2*j+3)/I(2*(j+1)*(j+2)*(j+3));
 vector<vector<I>> leg={{I(1)},{I(0),I(1)},{I(-.5),I(0),I(1.5)},{I(0),I(-1.5),I(0),I(2.5)}};
 auto moment=[&](int l,int ll,int p){I t;for(int a=0;a<=l;a++)for(int b=0;b<=ll;b++)if((a+b+p)%2==0)t=t+leg[l][a]*leg[ll][b]/I(a+b+p+1);return t;};
 for(int i=0;i<P;i++){
  auto a=ipow(I(38)+I(12)*u[i],30), b=ipow(I(12)+I(2)*u[i],16), c=ipow(I(1)-sq(u[i]),8);
  for(int d=0;d<=16;d++){
   K sh{};for(int j=d;j<=30;j++){I h0=h[j]*I(bin(j,d))*a[j-d];sh=add(sh,{h0,I(2*j)*h0});}
   for(int p=0;p<=d;p++)for(int l=p%2;l<L&&l<=p;l+=2){
    I M=moment(l,0,p);
    for(int e=0;e<=(p-l)/2;e++){
     int m=d-p+2*e;assert(m<=16-l);
     I z=I((1LL<<p)*bin(d,p)*bin((p-l)/2,e)*(e%2?-1:1))*b[d-p]*c[(p-l)/2]*M;
     rv[l][i][m]=add(rv[l][i][m],mul(sh,z));
    }
   }
  }
 }
 vector<vector<K>> G[L][L];
 I mm[L][L][19];
 for(int l=0;l<L;l++)for(int ll=0;ll<L;ll++){
  G[l][ll].assign(P,vector<K>(P));
  for(int p=0;p<=18;p++)
   if((p+l+ll)%2==0)mm[l][ll][p]=root(I((2*l+1)*(2*ll+1)))*moment(l,ll,p);
 }
 for(int i=0;i<P;i++)for(int j=0;j<P;j++){
  auto a=ipow(I(38)+I(12)*(u[i]+u[j])+I(2)*u[i]*u[j],18);
  auto b=ipow((I(1)-sq(u[i]))*(I(1)-sq(u[j])),12);
  I f(1);
  for(int d=0;d<=18;d++){
   if(d)f=f/I(4*d*(d+1));
   for(int p=0;p<=d;p++){
    I v=f*I((1LL<<p)*bin(d,p))*a[d-p];
    for(int l=0;l<L;l++)for(int ll=0;ll<L;ll++)if((p+l+ll)%2==0){
     I t=mm[l][ll][p]*v*b[(p+l+ll)/2];
     G[l][ll][i][j]=add(G[l][ll][i][j],{t,I(2*d)*t});
    }
   }
  }
 }
 vector<vector<K>> T[L][L],QQ[L][L];
 for(int l=0;l<L;l++)for(int ll=0;ll<L;ll++){
  int D=(17-l)*(17-ll);T[l][ll].assign(D,vector<K>(P));QQ[l][ll].assign(D,vector<K>(P));
  for(int m=0;m<17-l;m++)for(int a=0;a<17-ll;a++)for(int i=0;i<P;i++)
   T[l][ll][(17-ll)*m+a][i]=mul(prod(rv[l][i][m],unary[i]),U[i][a]*w[i]);
  for(int m=0;m<D;m++)for(int j=0;j<P;j++)for(int i=0;i<P;i++)
   QQ[l][ll][m][j]=add(QQ[l][ll][m][j],prod(T[l][ll][m][i],G[l][ll][i][j]));
 }
 K z00{};for(int j=0;j<P;j++)z00=add(z00,prod(QQ[0][0][0][j],T[0][0][0][j]));
 assert(z00.a.a>0);
 cout<<setprecision(18);
 cerr<<setprecision(18)<<z00.a.a<<" "<<z00.a.b<<" "<<z00.b.a<<" "<<z00.b.b<<endl;
 ofstream out(argv[2],ios::binary);
 for(int l=0;l<L;l++)for(int m=0;m<17-l;m++)for(int mm=0;mm<17-l;mm++)
 for(int ll=0;ll<L;ll++)for(int a=0;a<17-ll;a++)for(int aa=0;aa<17-ll;aa++){
  int i=(17-ll)*m+a,j=(17-ll)*mm+aa;
  K z{};for(int n=0;n<P;n++)z=add(z,prod(QQ[l][ll][i][n],T[l][ll][j][n]));
  I y=z.a/z00.a,k=z.b/z00.a;
  double ends[4]={(double)y.a,(double)y.b,(double)k.a,(double)k.b};
  ends[0]=nextafter(ends[0],-INFINITY);ends[1]=nextafter(ends[1],INFINITY);
  ends[2]=nextafter(ends[2],-INFINITY);ends[3]=nextafter(ends[3],INFINITY);
  out.write((char*)ends,sizeof(ends));
 }
}
