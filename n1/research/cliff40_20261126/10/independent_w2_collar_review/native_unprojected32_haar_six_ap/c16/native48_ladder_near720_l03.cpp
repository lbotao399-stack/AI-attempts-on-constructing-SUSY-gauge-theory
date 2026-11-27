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
#include <chrono>
#include <sstream>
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
 int n=a.n;assert(b.n==n&&n<=720);M c(n);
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
struct K{I a,b;K(I aa=I(),I bb=I()):a(aa),b(bb){}};
K kplus(K x,K y){return {x.a+y.a,x.b+y.b};}
K mul(K x,K y){return {x.a*y.a,x.a*y.b+x.b*y.a};}
K mul(K x,I y){return {x.a*y,x.b*y};}
J qjet(K x){return {x.a,I(),I(),x.b,I(),I()};}
array<vector<K>,4> coefficients(I v){
 array<vector<K>,4> V={vector<K>(17),vector<K>(16),vector<K>(15),vector<K>(14)};
 auto a=pw(I(38)+I(12)*v,30),b=pw(I(12)+I(2)*v,16),c=pw(I(1)-sq(v),8);
 array<I,31> h;h[0]=I(1);for(int j=0;j<30;j++)h[j+1]=h[j]*I(2*j+3)/I(2*(j+1)*(j+2)*(j+3));
 for(int n=0;n<=16;n++){
  K t;
  for(int j=n;j<=30;j++){I x=h[j]*I(bin(j,n))*a[j-n];t=kplus(t,K(x,I(2*j)*x));}
  for(int p=0;p<=n;p++){
   for(int l=p%2;l<=p&&l<=3;l+=2){
   I mom;
   if(l==0)mom=I(1)/I(p+1);
   if(l==1)mom=I(1)/I(p+2);
   if(l==2)mom=(I(3)/I(p+3)-I(1)/I(p+1))/I(2);
   if(l==3)mom=(I(5)/I(p+4)-I(3)/I(p+2))/I(2);
   for(int e=0;e<=(p-l)/2;e++){
    int m=n-p+2*e;
    assert(m<=16-l);
    I cp=I((1LL<<p)*bin(n,p)*bin((p-l)/2,e)*(e%2?-1:1))*b[n-p]*c[(p-l)/2]*mom;
    V[l][m]=kplus(V[l][m],mul(t,cp));
   }}
  }
 }
 for(auto &v:V)for(auto &x:v){x.a=x.a+I(-1e-13,1e-13);x.b=x.b+I(-1e-11,1e-11);}
 return V;
}
int main(int argc,char**argv){
 ifstream nodes(argv[1]);int d;nodes>>d;assert(d==720);int D=d*d;bool tags=false;
 vector<Q> points(d);vector<I> weights(d);
 I g=root(I(5)),h=root(I(2));
 for(int j=0;j<d;j++){
  int kind;nodes>>kind;
  for(int i=0;i<4;i++){int a,b;nodes>>a>>b;points[j][i]=(!a&&!b)?I():(I(a)+I(b)*g)*(kind?h/I(32):I(1)/I(4));}
  weights[j]=kind?I(2)/I(1575):I(1)/I(504);
 }
 assert(fegetround()==FE_TONEAREST);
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
   vector<J> one;for(auto &q:points){auto v=star(s,q,qp);if(tags)for(int j=3;j<6;j++)v[j]=I();one.push_back(v);}
   for(int i=0;i<d;i++)for(int j=0;j<d;j++)W[idx[s.b]][i*d+j]=sprod(W[idx[s.b]][i*d+j],one[s.a==0?i:j]);
  } else {
   bool rung=s.a!=s.c;if(rung)++nr;else assert(idx[s.b]+1==idx[s.d]);
   auto &Z=rung?W[idx[s.b]]:H[s.a][idx[s.b]];
   for(int i=0;i<d;i++)for(int j=0;j<d;j++){auto v=star(s,points[i],points[j]);if(tags&&!rung)for(int x=3;x<6;x++)v[x]=I();Z[i*d+j]=sprod(Z[i*d+j],v);}
  }
 }
 assert(ns==40&&nm==6&&nr==4);
 assert(argc==4);
 ifstream co(argv[3]);string line;getline(co,line);
 vector<K> u(966),v(966);u[0]=v[0]=K(I(1));
 for(int i=1;i<966;i++){
  getline(co,line);replace(line.begin(),line.end(),',',' ');stringstream ss(line);
  int ix;ss>>ix;assert(ix==i);
  double b[8];for(auto &x:b)ss>>x;assert(!ss.fail());
  u[i]=K(I(DOWN(b[0]),UP(b[1])),I(DOWN(b[2]),UP(b[3])));
  v[i]=K(I(DOWN(b[4]),UP(b[5])),I(DOWN(b[6]),UP(b[7])));
 }
 vector<K> Lb(D),Rb(D);
 vector<array<vector<K>,4>> vm;
 vector<vector<I>> ul;for(auto q:points){vm.push_back(coefficients(q[0]));ul.push_back(pw(q[0],16));}
 I norms[]={I(1),root(I(3)),root(I(5)),root(I(7))};
 for(int l=0;l<4;l++){
  int deg=17-l; int offs[]={0,289,545,770};int off=offs[l];
  vector<K> TempR(d*deg),TempL(d*deg);
  for(int p=0;p<d;p++)for(int j=0;j<deg;j++)for(int i=0;i<deg;i++){
   TempR[p*deg+j]=kplus(TempR[p*deg+j],mul(u[off+i*deg+j],vm[p][l][i]));
   TempL[p*deg+j]=kplus(TempL[p*deg+j],mul(v[off+i*deg+j],ul[p][i]));
  }
  for(int p=0;p<d;p++)for(int q=0;q<d;q++){
   K r,w;
   for(int j=0;j<deg;j++){
    r=kplus(r,mul(TempR[p*deg+j],vm[q][l][j]));
    w=kplus(w,mul(TempL[p*deg+j],ul[q][j]));
   }
   I b(1);if(l){I z;for(int j=1;j<4;j++)z=zadd(z,zmul(points[p][j],points[q][j]));
    I w=(I(1)-sq(points[p][0]))*(I(1)-sq(points[q][0]));
    if(l==1)b=z;
    if(l==2)b=(I(3)*sq(z)-w)/I(2);
    if(l==3)b=z*(I(5)*sq(z)-I(3)*w)/I(2);
    b=b*norms[l];
   }
   Rb[p*d+q]=kplus(Rb[p*d+q],mul(r,b));
   Lb[p*d+q]=kplus(Lb[p*d+q],mul(w,b));
  }
 }
 I ir(INFINITY,-INFINITY),il=ir;
 for(auto a:Rb){ir.a=min(ir.a,a.a.a);ir.b=max(ir.b,a.a.b);}
 for(auto a:Lb){il.a=min(il.a,a.a.a);il.b=max(il.b,a.a.b);}
 cerr<<setprecision(17)<<"R at 720 nodes ["<<ir.a<<","<<ir.b<<"], L ["<<il.a<<","<<il.b<<"]"<<endl;
 auto fromI=[&](I z, M &x, int at){
  double a=DOWN((double)z.a),b=UP((double)z.b);
  if(zero(z))a=b=0;
  x.m[at]=(a+b)/2;
  x.r[at]=UP(max(x.m[at]-a,b-x.m[at]));
  if(a==0&&b==0)x.r[at]=0;
 };
 struct MJ { vector<M> j; MJ(int n){for(int a=0;a<6;a++)j.emplace_back(n);} };
 auto convert=[&](vector<J>&z,bool transpose){
  MJ u(d);
  for(int p=0;p<d;p++)for(int q=0;q<d;q++)for(int a=0;a<6;a++)fromI(z[p*d+q][a],u.j[a],transpose?q*d+p:p*d+q);
  return u;
 };
 auto is_0=[](M const&M0){for(int t=0;t<M0.n*M0.n;t++)if(M0.m[t]!=0||M0.r[t]!=0)return false;return true;};
 auto mulJ=[&](MJ const&a,MJ const&b){
  bool A[6],B[6];for(int z=0;z<6;z++){A[z]=!is_0(a.j[z]);B[z]=!is_0(b.j[z]);}
  MJ c(d);
  for(int x=0;x<6;x++)if(A[x])for(int y=0;y<6;y++)if(B[y]&&x/3+y/3<2&&x%3+y%3<3){
   c.j[x+y]=add(c.j[x+y],mp(a.j[x],b.j[y]));
  }
  return c;
 };
 auto toI=[](M const&x,int p){if(x.m[p]==0&&x.r[p]==0)return I();return I(DOWN(x.m[p]-x.r[p]),UP(x.m[p]+x.r[p]));};
 {
  vector<J> v(D);
  for(int p=0;p<d;p++)for(int q=0;q<d;q++)v[p*d+q]=scl(sprod(W[3][p*d+q],qjet(Lb[p*d+q])),weights[p]*weights[q]);
  for(int t=2;t>=0;t--){
   auto a=convert(H[0][t],false),b=convert(H[1][t],true),x=convert(v,false);
   auto h00=mulJ(a,x),h01=mulJ(h00,b);
   for(int p=0;p<d;p++)for(int q=0;q<d;q++){
    int u=p*d+q;J Jv;for(int k=0;k<6;k++)Jv[k]=toI(h01.j[k],u);
    v[u]=scl(sprod(W[t][u],Jv),weights[p]*weights[q]);
   }
   cerr<<"completed actual near horizontal step "<<t<<endl;
   H[0][t].clear();H[1][t].clear();W[t+1].clear();
  }
  J z;
  for(int p=0;p<d;p++)for(int q=0;q<d;q++)z=sadd(z,sprod(v[p*d+q],qjet(Rb[p*d+q])));
  assert(z[1].a<=0&&z[1].b>=0&&z[4].a<=0&&z[4].b>=0);
  cout<<setprecision(19)<<"{\"atoms\":"<<d<<",\"row_l\":0,\"col_l\":0,\"all40_stars\":true,\"jets\":[";
  for(int a=0;a<6;a++){if(a)cout<<",";cout<<"["<<z[a].a<<","<<z[a].b<<"]";}cout<<"]}\n";
 }
}
