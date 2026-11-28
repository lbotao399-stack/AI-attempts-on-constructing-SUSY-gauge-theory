#define main earlier_star
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <string>
I readq(const char *p){
 string s(p);size_t x=s.find('/');auto a=[](auto t){long long k=stoll(t);if(k==0)return I(0);X v=k;return I(down(v),up(v));};
 return x==string::npos?a(s):a(s.substr(0,x))/a(s.substr(x+1));
}
K powk(K a,int n){K y{I(1),I(0)};for(int i=0;i<n;i++)y=prod(y,a);return y;}
K H(I x,I y,I r2x,I r2y){
 I g=sq(I(6)+x+y)+r2x+r2y, r=(r2x.b==0||r2y.b==0)?I(0):I(2)*root(r2x*r2y);I h=g+r,l=g-r;
 I p(1),v(1);K j{I(1),I(0)};
 for(int n=1;n<=24;n++){p=p*h;v=p+v*l;I z=c[n]*v/I(n+1);j=add(j,K{z,I(2*n)*z});}
 return j;
}
K H1(I x,I y,I r2x,I r2y){
 if(r2x.b==0||r2y.b==0)return {};
 I g=sq(I(6)+x+y)+r2x+r2y, r=I(2)*root(r2x*r2y);
 I a[25],b[25];a[0]=b[0]=I(1);for(int i=1;i<=24;i++){a[i]=a[i-1]*g;b[i]=b[i-1]*r;}
 K z{};for(int n=1;n<=24;n++){
  I cn(1),vv{};
  for(int k=0;k<=n;k++){
   if(k%2)vv=vv+cn*a[n-k]*b[k]/I(k+2);
   if(k<n)cn=cn*I(n-k)/I(k+1);
  }
  I v=c[n]*vv;z=add(z,K{v,I(2*n)*v});
 }
 return z;
}
K E(I x,I y,I r2x,I r2y){
 I q=r2x*r2y,j(1);K h{I(1),I(0)};
 for(int n=1;n<=12;n++){j=j*q/I((2*n)*(2*n+1));h=add(h,K{j,I(2*n)*j});}
 return prod(ej({1,0,0},x*y,I(0),false).p,h);
}
int main(int argc,char**argv){
 assert(argc==11);I out[6];for(int i=0;i<6;i++)out[i]=readq(argv[i+2]);
 I dd=readq(argv[8]),na=readq(argv[9]),nb=readq(argv[10]);I cosine=(na.b==0||nb.b==0)?I(0):dd/root(na*nb);
 c[0]=I(1);for(int i=1;i<=24;i++)c[i]=c[i-1]/I(4*i*(i+1));
 ifstream f(argv[1]);int n,a,b;f>>n>>a>>b;assert(n==145||n==151);
 vector<I> u(n),w(n),r(n);vector<K> Wf(n),Wt(n),Yw(n);array<vector<K>,3> UC;
 for(auto&x:UC)x.resize(n);
 for(int i=0;i<n;i++){
  u[i]=read(f);w[i]=read(f);r[i]=I(1)-sq(u[i]);
  auto F0=F(I(50)+I(14)*u[i]);K z{F0[0],F0[1]};
  auto p=[&](int k,int j){return prod(ej({k,0,0},u[i],I(0),false).p,powk(z,j));};
  Wf[i]=size(p(4,2),w[i]);Wt[i]=size(p(3,3),w[i]);
  Yw[i]=size(p(5,0),w[i]);
  UC[0][i]=UC[1][i]=size(p(2,2),w[i]);UC[2][i]=size(p(3,1),w[i]);
 }
 vector<K> HH(n*n),HL(n*n),EE(n*n),AC(n*n),DU(n);
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   HH[i*n+j]=HH[j*n+i]=H(u[i],u[j],r[i],r[j]);
   HL[i*n+j]=HL[j*n+i]=H1(u[i],u[j],r[i],r[j]);
   EE[i*n+j]=EE[j*n+i]=E(u[i],u[j],r[i],r[j]);
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  K ans{};for(int x=0;x<n;x++)ans=add(ans,prod(prod(Wt[x],HH[i*n+x]),EE[x*n+j]));
  AC[i*n+j]=ans;
 }
 // Boundary order p1, core x2, p2, core b34, core b36, separator v.
 // Actual a fringe: full p1, cap b34 (m4,n2).
 // Actual b fringe: full p2, full v; g fringe cap x2/b36 (m5,n1 each).
 auto full=[&](int qi,int u0){
  K ans{};for(int j=0;j<n;j++)ans=add(ans,prod(prod(Wf[j],H(out[qi],u[j],I(1)-sq(out[qi]),r[j])),HH[u0*n+j]));
  return ans;
 };
 auto full1=[&](int qi,int u0){
  K ans{};for(int j=0;j<n;j++)ans=add(ans,prod(prod(Wf[j],H1(out[qi],u[j],I(1)-sq(out[qi]),r[j])),HL[u0*n+j]));
  return ans;
 };
 auto cap=[&](int qi,int u0,int m,int n0){
  auto F0=F(I(64));K bas=prod(ej({m,0,0},I(1),I(0),false).p,powk(K{F0[0],F0[1]},n0));
  // Cap surrogate normalized by exact common cap Haar mass, not omitted physically.
  return prod(prod(bas,H(out[qi],I(1),I(1)-sq(out[qi]),I(0))),H(u[u0],I(1),r[u0],I(0)));
 };
 for(int i=0;i<n;i++){
  UC[0][i]=prod(UC[0][i],prod(full(0,i),cap(3,i,4,2)));
  DU[i]=size(prod(UC[1][i],prod(full1(2,i),full1(5,i))),I(3)*cosine);
  UC[1][i]=prod(UC[1][i],prod(full(2,i),full(5,i)));
  UC[2][i]=prod(UC[2][i],prod(cap(1,i,5,1),cap(4,i,5,1)));
 }
 K ans{},corr{};
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
  K G[3]{},aux{};
  for(int x=0;x<n;x++){
   K val=prod(AC[x*n+i],AC[x*n+j]);
   for(int q=0;q<2;q++)G[q]=add(G[q],prod(UC[q][x],val));
   aux=add(aux,prod(DU[x],val));
   G[2]=add(G[2],prod(UC[2][x],prod(EE[x*n+i],EE[x*n+j])));
  }
  K term=prod(prod(Yw[i],Yw[j]),prod(G[0],prod(G[1],G[2])));
  ans=add(ans,size(term,I(i==j?1:2)));
  corr=add(corr,size(prod(prod(Yw[i],Yw[j]),prod(G[0],prod(aux,G[2]))),I(i==j?1:2)));
 }
 cout<<setprecision(22)<<ans.a.a<<","<<ans.a.b<<","<<ans.b.a<<","<<ans.b.b<<","<<corr.a.a<<","<<corr.a.b<<","<<corr.b.a<<","<<corr.b.b<<"\n";
}
