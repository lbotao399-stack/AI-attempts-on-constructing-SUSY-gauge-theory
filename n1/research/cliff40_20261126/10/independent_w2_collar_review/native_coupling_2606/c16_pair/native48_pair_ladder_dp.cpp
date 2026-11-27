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
int main(int argc,char**argv){
 assert(argc==2&&fegetround()==FE_TONEAREST);
 ifstream f(string("native48_pair_ladder_")+argv[1]+".txt");int n,m,L;f>>n>>m>>L;assert(n==89&&m==25&&L==16);
 vector<I> u(n),w(n),r(n),a(m),b(m);
 for(int i=0;i<n;++i){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 for(int i=0;i<m;++i){a[i]=read(f);b[i]=read(f);}
 c[0]=I(1);for(int j=1;j<=N;++j)c[j]=c[j-1]/I(4*j*(j+1));

const int Jcut=4;
vector<vector<K>> Hu(2,vector<K>(n,K{I(1),I(0)}));
for(int t=0;t<2;t++){int d;f>>d;assert(d==5);
 for(int j=0;j<d;++j){int h,c;f>>h>>c;
  for(int z=0;z<n;++z){auto v=F(I(h*h+1)+I(2*h*c)*u[z]); Hu[t][z]=prod(Hu[t][z],K{v[0],v[1]});}
 }
 for(int z=0;z<n;++z)Hu[t][z]=size(Hu[t][z],w[z]);
}
using Tri=array<int,3>;
array<Tri,2> legs,srail;
for(auto &tr:legs)f>>tr[0]>>tr[1]>>tr[2];
for(auto &tr:srail)f>>tr[0]>>tr[1]>>tr[2];
assert(legs[0][0]==2&&legs[1][0]==6);
auto polys=[&](I z){
 array<I,Jcut+1> B;B[0]=I(1);B[1]=z;
 for(int l=2;l<=Jcut;++l)B[l]=(I(2*l-1)*z*B[l-1]-I(l-1)*B[l-2])/I(l);
 return B;
};
vector<array<I,Jcut+1>> legpol;
for(I z:a)legpol.push_back(polys(z));
auto kern=[&](Tri p,I u,I v,I d){
 auto x=F(I(p[0]*p[0]+2)+I(2*p[0])*(I(p[1])*u+I(p[2])*v)+I(2*p[1]*p[2])*d);
 return K{x[0],x[1]};
};
vector<array<K,Jcut+1>> r0(n*n),r1(n*n),s0(n*n),extra(n*n);
for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int z=0;z<m;++z){
 I d=u[i]*u[j]+r[i]*r[j]*a[z];
 K A=kern(legs[0],u[i],u[j],d);
 K B=kern(legs[1],u[i],u[j],d);
 K C=prod(kern(srail[0],u[i],u[j],d),kern(srail[1],u[i],u[j],d));
 for(int l=0;l<=Jcut;++l){
  I w=b[z]*legpol[z][l];
  r0[i*n+j][l]=add(r0[i*n+j][l],size(A,w));
  r1[i*n+j][l]=add(r1[i*n+j][l],size(B,w));
  s0[i*n+j][l]=add(s0[i*n+j][l],size(C,w));
 }
}
for(int l=0;l<=Jcut;++l){
 vector<K> tmp(n*n);
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){
  for(int k=0;k<n;++k)tmp[i*n+j]=add(tmp[i*n+j],prod(prod(r0[i*n+k][l],Hu[0][k]),s0[k*n+j][l]));
  tmp[i*n+j]=prod(tmp[i*n+j],Hu[1][j]);
 }
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)
  for(int k=0;k<n;++k)extra[i*n+j][l]=add(extra[i*n+j][l],prod(tmp[i*n+k],r1[j*n+k][l]));
}
 vector<vector<J>> Us(L,vector<J>(n));
 for(int i=0;i<L;++i){int d;f>>d;for(int x=0;x<n;++x)Us[i][x].p={I(1),I(0)};
  for(int j=0;j<d;++j){Fld p=load(f);for(int x=0;x<n;++x)
   Us[i][x]=certprod(Us[i][x],fj(p,u[x],I(0),r[x],I(0),I(0)),I(0));}
 }

struct Record{K aa,zz,J01,J10,J02;};
vector<vector<Record>> tr(L,vector<Record>(n*n));
for(int l=0;l<L;++l){
 Fld p=load(f),q=load(f);
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){
  K aa{},zz{},J01{},J10{},J02{};
   for(int k=0;k<m;++k){
    J F0=certprod(fj(p,u[i],u[j],r[i],r[j],a[k]),fj(q,u[i],u[j],r[i],r[j],a[k]),a[k]);
    if(l==8){
      K B{};
      for(int d=0;d<=Jcut;++d)B=add(B,size(extra[i*n+j][d],I(2*d+1)*legpol[k][d]));
      assert(B.a.a>0);
      J addon{};addon.p=B;F0=certprod(F0,addon,a[k]);
    }
    aa=add(aa,size(F0.p,b[k]));
    zz=add(zz,size(F0.p,b[k]*a[k]));
    if(p.active()||q.active()){
     J01=add(J01,size(add(size(F0.A,a[k]),F0.B),b[k]));
     J10=add(J10,size(add(F0.A,size(F0.B,a[k])),b[k]/I(3)));
     J02=add(J02,size(F0.S,b[k]));
    }
   }

  if(l==L-1)assert(!p.active()&&!q.active());
  tr[l][i*n+j]={aa,zz,J01,J10,J02};
 }
}
K z{},d{};
for(int seed=0;seed<n;++seed){
 vector<K> v(n),a1(n),a2(n);
 auto apply=[&](int i){for(int j=0;j<n;++j){
  J q=Us[i][j];q.p=size(q.p,w[j]);q.A=size(q.A,w[j]);q.S=size(q.S,w[j]);
  a2[j]=add(add(prod(a2[j],q.p),prod(v[j],q.S)),size(prod(a1[j],q.A),I(2)/I(3)));
  a1[j]=add(prod(a1[j],q.p),prod(v[j],q.A));v[j]=prod(v[j],q.p);
 }};
 v[seed]={I(1),I(0)};
 apply(0);
 for(int l=0;l<L-1;++l){
  vector<K> V(n),A1(n),A2(n);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   auto &x=tr[l][i*n+j];
   V[j]=add(V[j],prod(v[i],x.aa));
   A1[j]=add(A1[j],add(prod(a1[i],x.zz),prod(v[i],x.J01)));
   A2[j]=add(A2[j],add(add(prod(a2[i],x.aa),prod(v[i],x.J02)),size(prod(a1[i],x.J10),I(2))));
  }
  v=V;a1=A1;a2=A2;apply(l+1);
 }
 for(int i=0;i<n;++i){auto &x=tr[L-1][i*n+seed];z=add(z,prod(v[i],x.aa));d=add(d,prod(a2[i],x.aa));}
}
 I o=d.a/z.a;I k=(d.b-o*z.b)/z.a;
 cout<<setprecision(numeric_limits<X>::max_digits10);
 auto show=[&](I a){cout<<"["<<down(a.a)<<","<<up(a.b)<<"]";};
 char dquote=34;
 cout<<"{"<<dquote<<"key"<<dquote<<":"<<dquote<<argv[1]<<dquote;
 auto emit=[&](string a,I b){cout<<","<<dquote<<a<<dquote<<":";show(b);};
 emit("Z",z.a);emit("Zk",z.b);emit("Q",d.a);emit("Qk",d.b);emit("hessian",o);emit("mixed",k);cout<<"}"<<endl;
}
