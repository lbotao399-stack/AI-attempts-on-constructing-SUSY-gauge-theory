#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <string>
#include <sstream>
#include <cstdint>
struct Jet{array<I,6> x;};
using V=array<Jet,4>;
constexpr int NX=145,NY=49,NA=13, NJ=NX*NY*NA;
using Tape=vector<V>;
int idx(int p,int r,int a){return (p*NY+r)*NA+a;}
I sc(I x,I k){return x*k;}
I hull(I x,I y){return I(min(x.a,y.a),max(x.b,y.b));}
I meet(I x,I y){I r(max(x.a,y.a),min(x.b,y.b));assert(r.a<=r.b);return r;}
X absup(I x){return max(abs(x.a),abs(x.b));}
X cp(I x){return (x.a+x.b)/2;}
I mid(I x,I y){return I(down((x.a+y.a)*.5),up((x.b+y.b)*.5));}
struct Tran {I a,b;};
Jet shift(Jet const&r,Tran z){
 auto &h=r.x;I a=z.a,b=z.b;
 I pa=h[2]-a*h[0],pb=h[1]-b*h[0];
 I pc=h[4]-I(2)*a*h[2]+sq(a)*h[0];
 I pm=h[3]-b*h[2]-a*pb;
 I pt=h[5]-b*h[4]-I(2)*a*(h[3]-b*h[2])+sq(a)*pb;
 return Jet{{h[0],pb,pa,pm,pc,pt}};
}
I jval(Jet const&v){
 I z=v.x[0],b=v.x[1]/z,a=v.x[2]/z,m=v.x[3]/z,c=v.x[4]/z,t=v.x[5]/z;
 return t-b*c-I(2)*a*m+I(2)*sq(a)*b;
}
X bound(Tape const&t){
 array<Tran,4> tr;I B(inf,-inf);array<I,4>A;
 for(int i=0;i<4;i++)A[i]=I(inf,-inf);
 for(auto &r:t){if(r[0].x[0].a<=0)return inf;
  B=hull(B,r[0].x[1]/r[0].x[0]);
  for(int q=0;q<4;q++){if(r[q].x[0].a<=0)return inf;A[q]=hull(A[q],r[q].x[2]/r[q].x[0]);}
 }
 for(int q=0;q<4;q++)tr[q]={I(cp(A[q])),I(cp(B))};
 X mx=-inf;array<I,4>M,C,AA,BB;
 for(int q=0;q<4;q++)M[q]=C[q]=AA[q]=BB[q]=I(inf,-inf);
 for(auto &r:t){
  array<I,4> g;
  for(int q=0;q<4;q++){
   auto v=shift(r[q],tr[q]);g[q]=jval(v);
   I z=v.x[0];BB[q]=hull(BB[q],v.x[1]/z);AA[q]=hull(AA[q],v.x[2]/z);
   M[q]=hull(M[q],v.x[3]/z);C[q]=hull(C[q],v.x[4]/z);
  }
  X off=absup(g[3]-(g[0]+g[1])*I(.5));
  mx=max(mx,max(g[2].b,max(up(g[0].b+off),up(g[1].b+off))));
 }
 auto rad=[](I x){return up(up(x.b-x.a)*.5);};
 array<I,4> eps;
 for(int q=0;q<4;q++){
  X ar=rad(AA[q]);I b(rad(BB[q]));
  // Shift center need not be perfect: |E b|<=sup |b|, a^2 need not center.
  // Exact correction: cov(b,c)+2cov(a,m)-2cov(a²,b)-2Var(a) E b.
  X square_range=sq(AA[q]).b-sq(AA[q]).a;
  eps[q]=b*I(rad(C[q]))+I(2)*I(ar)*I(rad(M[q]))+b*I(up(square_range))+I(2)*sq(I(ar))*I(absup(BB[q]));
 }
 I crossing=eps[3]+I(.5)*(eps[0]+eps[1]);I g=max(eps[2].b,max((eps[0]+crossing).b,(eps[1]+crossing).b));
 return (I(mx)+g).b;
}
pair<Tape,Tape> split(Tape const&t,int ax){
 Tape a(t.size()),b(t.size());vector<V> z;
 if(ax==0)z.resize(NX);else if(ax==1)z.resize(NY);else z.resize(NA);
 for(int i=0;i<(ax==0?1:NX);i++)for(int j=0;j<(ax==1?1:NY);j++)for(int k=0;k<(ax==2?1:NA);k++){
  int stride=ax==0?NY*NA:(ax==1?NA:1);int base=idx(i,j,k),n=z.size()-1;
  for(int l=0;l<=n;l++)z[l]=t[base+l*stride];
  a[base]=z[0];b[base+n*stride]=z[n];
  for(int row=1;row<=n;row++){
   for(int l=0;l<=n-row;l++)for(int q=0;q<4;q++)for(int f=0;f<6;f++)z[l][q].x[f]=mid(z[l][q].x[f],z[l+1][q].x[f]);
   a[base+row*stride]=z[0];b[base+(n-row)*stride]=z[n-row];
  }
 }
 return {move(a),move(b)};
}
int main(int argc,char**argv){
 if(argc==2&&string(argv[1])=="--selftest"){
  V l{},r{};
  for(int q=0;q<4;q++){
   l[q]=Jet{{I(1),I(-1),I(0),I(0),I(-1),I(.75)}};
   r[q]=Jet{{I(1),I(1),I(0),I(0),I(1),I(.75)}};
   assert(jval(l[q]).b<0&&jval(r[q]).b<0);
  }
  Tape t={l,r};X u=bound(t);assert(u>=.75);
  cout<<"negative-control: twice negative coefficients but mixed J=.75; gate correctly refuses, upper "<<u<<"\n";
  return 0;
 }
 assert(argc==5);ifstream f(argv[1]),g(argv[2]);int side=atoi(argv[3]),depth=atoi(argv[4]);
 X D[3][NX]{};for(int a=0;a<3;a++)for(int j=0;j<(a==0?NX:(a==1?NY:NA));j++){g>>D[a][j];assert(D[a][j]>0);}
 Tape t(NJ);string row;int count=0;
 while(getline(f,row)){
  replace(row.begin(),row.end(),',',' ');replace(row.begin(),find(row.begin(),row.end(),' '),'-',' ');
  stringstream s(row);int i,j,k;string c;X skip;
  s>>i>>j>>k>>c>>skip>>skip;int q=c=="z"?0:c=="x"?1:c=="y"?2:c=="diag"?3:-1;
  assert(0<=i&&i<NX&&0<=j&&j<NY&&0<=k&&k<NA&&q>=0);
  for(int ix=0;ix<6;ix++){X lo,hi;s>>lo>>hi;assert(!s.fail());t[idx(i,j,k)][q].x[ix]=I(down(lo),up(hi))*I(1e-90);}
  count++;
 }
 assert(count==4*NJ);
 if(side){
  X ch[13][13]{};
  for(int n=0;n<=12;n++)for(int k=0;k<=n;k++)ch[n][k]=k==0||k==n?1:ch[n-1][k-1]+ch[n-1][k];
  for(int i=0;i<NX;i++)for(int j=0;j<NY;j++){
   V p[13];for(int a=0;a<13;a++)p[a]=t[idx(i,j,a)];
   for(int a=0;a<13;a++)for(int q=0;q<4;q++)for(int f=0;f<6;f++){
    I sum{};
    for(int k=a;k<13;k++)sum=sum+p[k][q].x[f]*I(((12-k)%2?-1:1)*ch[12-a][k-a]);
    t[idx(i,j,a)][q].x[f]=sum;
   }
  }
 }
 X high=0;
 auto powD=[&](int i,int j,int a) {return I(down(D[0][i]),up(D[0][i]))*I(down(D[1][j]),up(D[1][j]))*I(down(D[2][a]),up(D[2][a]));};
 for(int i=0;i<NX;i++)for(int j=0;j<NY;j++)for(int a=0;a<NA;a++)high=max(high,(t[idx(i,j,a)][0].x[0]/powD(i,j,a)).b);
 for(int i=0;i<NX;i++)for(int j=0;j<NY;j++)for(int a=0;a<NA;a++){
  X p=(I(1.02e-9)*I(high)*powD(i,j,a)).b;
  V &r=t[idx(i,j,a)];for(int q=0;q<4;q++)for(auto &z:r[q].x)z=z+I(-p,p);
  for(int f:{0,1}){I m=r[0].x[f];for(int q=1;q<4;q++)m=meet(m,r[q].x[f]);for(int q=0;q<4;q++)r[q].x[f]=m;}
 }
 X glob=-inf;int closed=0;
 auto check=[&](auto &fn,Tape&& v,int h,X hi,X lo)->void{
  X m=bound(v);
  if(m<-0.05||h==depth){cout<<setprecision(22)<<"panel "<<lo<<" "<<hi<<" finite "<<m<<"\n"; glob=max(glob,m);closed++;return;}
  auto p=split(v,0); Tape().swap(v);X c=(hi+lo)*.5;
  fn(fn,move(p.first),h+1,c,lo);fn(fn,move(p.second),h+1,hi,c);
 };
 check(check,move(t),0,1,0);
 cout<<setprecision(22)<<"total side "<<side<<" panels "<<closed<<" finite "<<glob<<"\n"; assert(glob<-0.05);
}
