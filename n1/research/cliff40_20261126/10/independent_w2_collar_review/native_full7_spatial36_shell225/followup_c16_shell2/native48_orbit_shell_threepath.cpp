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
const int N=24; I c[N+1];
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

K size(K z,I f){return {z.a*f,z.b*f};}
struct Fld{int h=0,a=0,b=0,d0=0,d1=0,d2=0,g0=0,g1=0,g2=0,g3=0;
 bool active()const{return d0||d1||d2||g0||g1||g2||g3;}
};
Fld load(ifstream &f){Fld x; f>>x.h>>x.a>>x.b>>x.d0>>x.d1>>x.d2>>x.g0>>x.g1>>x.g2>>x.g3;assert(f.good());return x;}
struct J{K p,A,B,C,S;};
J fj(Fld p,I u,I v,I ru,I rv,I z){
 I d=u*v+ru*rv*z;
 auto F0=F(I(p.h*p.h+p.a*p.a+p.b*p.b)+I(2*p.h*p.a)*u+I(2*p.h*p.b)*v+I(2*p.a*p.b)*d);
 J r{};r.p={F0[0],F0[1]};
 if(!p.active())return r;
 I a=I(2)*ru*(I(-p.d0)+I(p.d2)*v);
 I b=I(2)*rv*(I(-p.d1)-I(p.d2)*u);
 I c=I(-2*p.d2)*ru*rv;
 I vss=I(-2)*(I(p.g0)+I(p.g1)*u+I(p.g2)*v+I(p.g3)*d);
 I sss=(sq(a)+sq(b)+I(2)*a*b*z+sq(c)*(I(1)-sq(z)))/I(3);
 K p1{F0[2],F0[3]},p2{F0[4],F0[5]};
 r.A=size(p1,a);r.B=size(p1,b);r.C=size(p1,c);
 r.S=add(size(p1,vss),size(p2,sss));
 return r;
}
J certprod(J x,J y,I z){
 J r{};
 r.p=prod(x.p,y.p);
 r.A=add(prod(x.p,y.A),prod(x.A,y.p));
 r.B=add(prod(x.p,y.B),prod(x.B,y.p));
 r.C=add(prod(x.p,y.C),prod(x.C,y.p));
 K vc=add(add(prod(x.A,y.A),prod(x.B,y.B)),add(size(add(prod(x.A,y.B),prod(x.B,y.A)),z),size(prod(x.C,y.C),I(1)-sq(z))));
 r.S=add(add(prod(x.S,y.p),prod(x.p,y.S)),size(vc,I(2)/I(3)));
 return r;
}
struct Exp{int h,d,e;};
J ej(Exp E,I u,I r,bool second){
 // Derivatives of the finite degree48 pure exp polynomial, returning exact polynomial jets.
 I p=I(E.h)*u;I coef[49];coef[0]=I(1);for(int n=1;n<=48;n++)coef[n]=coef[n-1]/I(n);
 I v, vk, dx,dxk, dd,ddk;
 for(int n=48;n>=0;n--){
  v=v*p+coef[n];vk=vk*p+I(n)*coef[n];
  if(n>=1){dx=dx*p+I(n)*coef[n];dxk=dxk*p+I(n*n)*coef[n];}
  if(n>=2){dd=dd*p+I(n*(n-1))*coef[n];ddk=ddk*p+I(n*n*(n-1))*coef[n];}
 }
 K D{dx,dxk},DD{dd,ddk};J o{};o.p={v,vk};
 (second?o.B:o.A)=size(D,I(E.d)*r);
 o.S=add(size(D,I(E.e)*u),size(DD,I(E.d*E.d)*sq(r)/I(3)));
 return o;
}
int main(int argc,char**argv){
 assert(argc==3&&fegetround()==FE_TONEAREST);
 ifstream f(argv[1]),g(argv[2]);int n,m;f>>n>>m;assert(n==124&&m==18);vector<I> u,w,r,z,zw;
 for(int i=0;i<n;i++){u.push_back(read(f));w.push_back(read(f));r.push_back(root(I(1)-sq(u.back())));}
 for(int i=0;i<m;i++){z.push_back(read(f));zw.push_back(read(f));}
 u.push_back(I(1));w.push_back(I(1));r.push_back(I(0));
 c[0]=I(1);for(int i=1;i<=N;i++)c[i]=c[i-1]/I(4*i*(i+1));
 vector<Fld> batches[5];
 for(int k=0;k<5;k++){int d;g>>d;assert(d<9);for(int a=0;a<d;a++)batches[k].push_back(load(g));}
 assert(batches[3].size()==1&&batches[4].size()==1);
 Exp E[3];for(auto &a:E)g>>a.h>>a.d>>a.e;
 vector<J> p[3];
 for(int j=0;j<3;j++)for(int i=0;i<=n;i++){
  J v=ej(E[j],u[i],r[i],false);
  for(Fld a:batches[j])v=certprod(v,fj(a,u[i],I(1),r[i],I(0),I(0)),I(0));
  p[j].push_back(v);
 }
 cout<<setprecision(19);
 for(int mask:{0,3,4,7}){
  K p0{},ss{};
  for(int j=mask&4?0:n;j<(mask&4?n:n+1);j++){
   J out=p[2][j];
   for(int k=0;k<2;k++){
    J branch;
    bool free=mask>>k&1;
    for(int i=free?0:n;i<(free?n:n+1);i++)for(int a=0;a<(free?m:1);a++){
     I zz=free?z[a]:I(0),ww=w[i]*(free?zw[a]:I(1));
     auto v=certprod(p[k][i],fj(batches[3+k][0],u[i],u[j],r[i],r[j],zz),zz);
     branch.p=add(branch.p,size(v.p,ww));branch.S=add(branch.S,size(v.S,ww));
     branch.A=add(branch.A,size(add(size(v.A,zz),v.B),ww));
    }
    // Mean first source vector points along center; true rank-two angular S terms with all other factors scalar average away.
    out=certprod(out,branch,I(1));
   }
   p0=add(p0,size(out.p,w[j]));ss=add(ss,size(out.S,w[j]));
  }
  cout<<mask<<","<<p0.a.a<<","<<p0.a.b<<","<<p0.b.a<<","<<p0.b.b<<","<<ss.a.a<<","<<ss.a.b<<","<<ss.b.a<<","<<ss.b.b<<"\n";
 }
}
