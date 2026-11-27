#define main earlier_star_program
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <Accelerate/Accelerate.h>
struct Mat{ vector<double>a,b;Mat(int n):a(n*n),b(n*n){} };
enum{NCH=6};
using Jet=array<Mat,NCH>;
void setv(Mat&m,int i,I x){ assert(x.b>=0);m.a[i]=max(0.,nextafter((double)x.a,-INFINITY));m.b[i]=nextafter((double)x.b,INFINITY); }
I getv(const Mat&m,int i){return I(m.a[i],m.b[i]);}
Mat mm(const Mat&A,const Mat&B,int n){Mat c(n);for(int t=0;t<2;t++){
 auto &a=t?A.b:A.a;auto &b=t?B.b:B.a;auto &v=t?c.b:c.a;
 cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,n,n,n,1,a.data(),n,b.data(),n,0,v.data(),n);
 for(double &x:v){assert(isfinite(x)&&x>=0);x=t?nextafter(x*(1+1.e-12),INFINITY):max(0.,nextafter(x*(1-1.e-12),-INFINITY));}
 }return c;}
Mat ma(const Mat&A,const Mat&B,int n){Mat c(n);for(int i=0;i<n*n;i++){
 c.a[i]=max(0.,nextafter(A.a[i]+B.a[i],-INFINITY));c.b[i]=nextafter(A.b[i]+B.b[i],INFINITY);}return c;}
Jet mk(int n){return {Mat(n),Mat(n),Mat(n),Mat(n),Mat(n),Mat(n)};}
K sumprod(vector<K> &A,vector<K> &B){K c{};for(int i=0;i<(int)A.size();i++)c=add(c,prod(A[i],B[i]));return c;}
int main(int argc,char **argv){
 ifstream f(argv[1]);int n;f>>n;
 vector<I> u(n),r(n),w(n);
 for(int i=0;i<n;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 c[0]=I(1);for(int j=1;j<=N;j++)c[j]=c[j-1]/I(4*j*(j+1));
 vector<vector<K>> D(20,vector<K>(n));vector<int> h(20);
 for(int a=0;a<20;a++){ int t;f>>h[a]>>t;vector<pair<int,int>> B(t);
 for(auto &v:B)f>>v.first>>v.second;
 for(int i=0;i<n;i++){
  // Center k derivative by +h so the derivatives used by BLAS remain nonnegative.
  // Exact polynomial exception: (h*u+h) times degree48 polynomial at direct field.
  K g=ej({h[a],0,0},u[i],r[i],false).p;g.b=g.a*I(h[a])*(u[i]+I(1));
  for(auto [p,q]:B){auto v=F(sq(I(p)+I(q)*u[i])+sq(r[i]));g=prod(g,{v[0],v[1]});}
  D[a][i]=g;
 }}
 int s;f>>s;int offset=0;for(int a:h)offset+=a;
 for(int t=0;t<s;t++){
  int g,k,l,m;f>>g>>k>>l>>m;offset+=g;
  vector<vector<K>> B(3,vector<K>(n));
  for(int i=0;i<n;i++){
   K t0=ej({g,0,0},u[i],r[i],false).p;t0.b=t0.a*I(g)*(u[i]+I(1));
   for(int j=0;j<n;j++){
    auto E=ej({1,0,0},u[i]*u[j],I(0),false).p;
    // positive one-link I0 series: even only; multiply e^{u_i*u_j}
    I rr2=sq(r[i])*sq(r[j]);I z(1),zk(0),y(1);
    for(int mm=1;mm<=10;mm++){y=y*rr2/I((2*mm)*(2*mm+1));z=z+y;zk=zk+I(2*mm)*y;}
    K G{E.a*z,E.a*(z*(I(1)+u[i]*u[j])+zk)};
    B[0][j]=G;B[1][j]=size(prod(G,D[l][j]),w[j]);B[2][j]=size(prod(G,D[m][j]),w[j]);
   }
   K pl{},pm{};for(int j=0;j<n;j++){pl=add(pl,B[1][j]);pm=add(pm,B[2][j]);}
   for(int j=0;j<n;j++)B[0][j]=prod(B[0][j],prod(t0,prod(pl,pm)));
   // B[0] depends on auxiliary i; accumulation is stored outside.
   for(int j=0;j<n;j++){
    // accumulate each hub radial j; separate array (future iterations)
    static vector<K> Sum; if(i==0&&j==0)Sum.assign(n,{});
    Sum[j]=add(Sum[j],size(B[0][j],w[i]));
    if(i+1==n)D[k][j]=prod(D[k][j],Sum[j]);
   }
  }
  offset+=3; // +1 k score per primitive decorated bond
 }
 int C[8],H[8];for(int &a:C)f>>a;for(int &a:H)f>>a;
 int take=argc>2?atoi(argv[2]):3;assert(take<=7);
 array<I,6> total{};
 for(int L=0;L<=take;L++){
  I gm[28]{};I q(1);for(int z=1;z<=L;z++)q=q*I(z)/I(2*z+1);gm[L]=q;
  for(int m=L;m+2<28;m+=2)gm[m+2]=gm[m]*I((m+1)*(m+2))/I((m+2-L)*(m+L+3));
  Jet trace=mk(n);
  for(int e=0;e<8;e++){
   Jet M=mk(n);
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    I h=I(H[e])+u[i]+u[j],ra=sq(r[i])+sq(r[j]),g=sq(h)+ra,z=I(2)*r[i]*r[j],out[NCH]{},a[25],b[25];
    a[0]=b[0]=I(1);for(int t=1;t<=24;t++){a[t]=a[t-1]*g;b[t]=b[t-1]*z;}
    for(int p=L;p<=24;p++){
     I Cc(1),sc{},tp{};
     for(int m=0;m<=p;m++){
      if(m>=L){
       sc=sc+Cc*a[p-m]*b[m]*gm[m];
       if(p<24)tp=tp+Cc*a[p-m]*b[m]*(ra*gm[m]+z*gm[m+1]);
      }
      // tp term z*gm[m+1] also needs m=L-1; add independently below.
      Cc=Cc*I(p-m)/I(m+1);
     }
     I val=c[p]*sc;out[0]=out[0]+val;out[1]=out[1]+I(2*p)*val;
     if(e==7 /* tagged edge located by input order check below */ && p<24){
      if(L>0 && p>=L-1){ /* handled in general branch below */ }
      I v=c[p+1]*I(2*(p+1))*(h+I(1))*sc;
      out[4]=out[4]+v;out[5]=out[5]+I(2*(p+1))*v; I split=c[p+1]*I(4*(p+1))*sc;out[2]=out[2]+split;out[3]=out[3]+I(2*(p+1))*split;
     }
    }
    if(e==7)for(int p=0;p<=22;p++){
      I Cc(1),tp{};
      for(int m=0;m<=p;m++){tp=tp+Cc*a[p-m]*b[m]*(ra*gm[m]+z*gm[m+1]);Cc=Cc*I(p-m)/I(m+1);}
      I q=c[p+2]*I(4*(p+1)*(p+2))/I(3)*tp;
      out[2]=out[2]+q;out[3]=out[3]+I(2*(p+2))*q;
    }
    K G=size(D[C[e]][i],w[i]); I P=G.a*out[0];int ij=i*n+j;
    setv(M[0],ij,P);setv(M[1],ij,G.b*out[0]+G.a*out[1]);
    if(e==7)for(int d=2;d<6;d+=2){setv(M[d],ij,G.a*out[d]);setv(M[d+1],ij,G.b*out[d]+G.a*out[d+1]);}
   }
   if(e==0)trace=move(M);
   else{
    Jet R=mk(n);R[0]=mm(trace[0],M[0],n);R[1]=ma(mm(trace[0],M[1],n),mm(trace[1],M[0],n),n);
    if(e==7)for(int d=2;d<6;d+=2){R[d]=mm(trace[0],M[d],n);R[d+1]=ma(mm(trace[0],M[d+1],n),mm(trace[1],M[d],n),n);}
    trace=move(R);
   }
  }
  cout<<L;for(int k=0;k<6;k++){I x;for(int i=0;i<n;i++)x=x+getv(trace[k],i*n+i)*I(2*L+1); total[k]=total[k]+x; cout<<','<<setprecision(22)<<x.a<<','<<x.b;}cout<<endl;
 }
 cerr<<"shift="<<offset<<endl;
}
