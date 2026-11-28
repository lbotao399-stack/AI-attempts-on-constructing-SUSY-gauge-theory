#define main earlier_star_program
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <Accelerate/Accelerate.h>
struct V{K p,a,s;}; // s is averaged ss, a is axial vector component, not Haar avg
V vp(V a,V b){return {prod(a.p,b.p),add(prod(a.a,b.p),prod(a.p,b.a)),add(add(prod(a.s,b.p),prod(a.p,b.s)),size(prod(a.a,b.a),I(2)/I(3)))};}
V va(V a,V b){return{add(a.p,b.p),add(a.a,b.a),add(a.s,b.s)};}
V vm(V a,I w){return{size(a.p,w),size(a.a,w),size(a.s,w)};}
V ext(int h,int d,int e,I u,I r){
 auto E=ej({h,0,0},u,r,false).p;E.b=E.a*I(h)*(u+I(1));
 return {E,prod(E,{I(d)*r,I(d)*r}),prod(E,{I(-e)*u+I(d*d)*sq(r)/I(3),I(-e)*u+I(2*d*d)*sq(r)/I(3)})};
}
V un(int h,int d,int e,int b,I u,I r){
 auto z=F(sq(I(h)+I(b)*u)+sq(r));I gp=I(2*b*d)*r,gpp=I(2*d*d)-I(2*e)*(I(h)+I(b)*u);
 K f1{z[2],z[3]},f2{z[4],z[5]};
 return{{z[0],z[1]},size(f1,gp),add(size(f1,gpp),size(f2,sq(gp)/I(3)))};
}
struct W{K b0,b1;};
W bond01(I ui,I uj,I ri,I rj){
 I rr=ri*rj,y=sq(rr),term(1);I j0(1),j0k,j1,j1k;
 for(int m=0;m<=10;m++){
  if(m)term=term*y/I(2*m*(2*m+1));
  j0=j0+(m?term:I(0));j0k=j0k+I(2*m)*term;
  I z=term*rr/I(2*m+3);j1=j1+z;j1k=j1k+I(2*m+1)*z;
 }
 auto e=ej({1,0,0},ui*uj,I(0),false).p.a;I t=I(1)+ui*uj;
 return{{e*j0,e*(t*j0+j0k)},{e*j1,e*(t*j1+j1k)}};
}
V xv(W w,V v){return{prod(w.b0,v.p),prod(w.b1,v.a),prod(w.b0,v.s)};}
struct Y{K z,s,ss;};
Y ya(Y a,Y b){return{add(a.z,b.z),add(a.s,b.s),add(a.ss,b.ss)};}
Y yf(Y a,K b){return{prod(a.z,b),prod(a.s,b),prod(a.ss,b)};}
Y ym(Y a,I b){return{size(a.z,b),size(a.s,b),size(a.ss,b)};}
struct Loc{K z,a,q,t;};
Loc pro(Loc l,Loc r){return{prod(l.z,r.z),add(prod(l.a,r.z),prod(l.z,r.a)),
 add(prod(l.q,r.z),prod(l.z,r.q)),add(add(prod(l.t,r.z),prod(l.z,r.t)),size(prod(l.a,r.a),I(2)))};}
Loc ex(int h,int d,int e,I u,I r){
 auto a=ej({h,0,0},u,r,false).p;a.b=a.a*I(h)*(u+I(1));I v=I(d)*r,t=I(d*d)*sq(r),q=I(-e)*u;
 return {a,prod(a,{v,v}),prod(a,{q,q}),prod(a,{t,I(2)*t})};
}
Loc fx(int h,int d,int e,int b,I u,I r){
 auto v=F(sq(I(h)+I(b)*u)+sq(r));I g=I(2*b*d)*r,q=I(2*d*d)-I(2*e)*(I(h)+I(b)*u);
 return{{v[0],v[1]},size({v[2],v[3]},g),size({v[2],v[3]},q),size({v[4],v[5]},sq(g))};
}
K kern(int h0,int l,I u,I v,I ru,I rv){
 if(h0==8){
  I x=u*v,y=ru*rv,c1(1),c2(1),x1(1),k1(1);K K1{},K2{};
  for(int q=0;q<=24;q++){
   K1=add(K1,{c1*x1,I(q)*c1*x1});
   x1=x1*x;c1=c1/I(q+1);
  }
  for(int p=0;p<l;p++){c2=c2/I(2*p+3);k1=k1*y;}
  for(int j=0;j<=12;j++){
   K2=add(K2,{c2*k1,I(l+2*j)*c2*k1});
   c2=c2/I((2*j+2)*(2*l+2*j+3));k1=k1*sq(y);
  }
  return size(prod(K1,K2),I(1)/I(256));
 }
 I h=I(h0)+u+v,g=sq(h)+sq(ru)+sq(rv),zz=I(2)*ru*rv;
 I gm[26]{};I q(1);for(int j=1;j<=l;j++)q=q*I(j)/I(2*j+1);gm[l]=q;
 for(int m=l;m+2<26;m+=2)gm[m+2]=gm[m]*I((m+1)*(m+2))/I((m+2-l)*(m+l+3));
 I a[25],b[25];a[0]=b[0]=I(1);for(int t=1;t<=24;t++){a[t]=a[t-1]*g;b[t]=b[t-1]*zz;}
 K A{};
 for(int k=l;k<=24;k++){
  I B(1),x{};
  for(int m=0;m<=k;m++){
    if(m>=l&&(m-l)%2==0)x=x+B*a[k-m]*b[m]*gm[m];
    if(m!=k)B=B*I(k-m)/I(m+1);
  }
  I y=c[k]*x;A=add(A,{y,I(2*k)*y});
 }
 return size(A,I(1)/I(256));
}
#include <map>
#include <functional>
Y yp(Y a,Y b){return{prod(a.z,b.z),add(prod(a.s,b.z),prod(a.z,b.s)),add(add(prod(a.ss,b.z),prod(a.z,b.ss)),size(prod(a.s,b.s),I(2)))};}
using Arr=vector<double>;
struct M{Arr c,r;M(int n=0):c(n*n),r(n*n){}};
struct MK{M p,k;MK(int n=0):p(n),k(n){}};
int n;I Mp(M const &m,int i){
 return {down((X)m.c[i]-(X)m.r[i]),up((X)m.c[i]+(X)m.r[i])};
}
void setm(M&m,int j,I t){double c=(double)((t.a+t.b)/2);m.c[j]=c;m.r[j]=nextafter((double)max(abs((X)c-t.a),abs((X)c-t.b)),INFINITY);}
void setj(MK&m,int j,K t){setm(m.p,j,t.a);setm(m.k,j,t.b);}
void gem(Arr const&a,Arr const&b,Arr&c){
 cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,n,n,n,1,a.data(),n,b.data(),n,0,c.data(),n);
}
M mm2(M const&a,M const&b){
 M r(n);Arr abC(a.c.size()),bbC(b.c.size()),abE(a.c.size()),r1(a.c.size()),r2(a.c.size()),r3(a.c.size());
 for(int i=0;i<n*n;i++){abC[i]=abs(a.c[i]);bbC[i]=abs(b.c[i]);abE[i]=nextafter(abC[i]+a.r[i],INFINITY);}
 gem(a.c,b.c,r.c);gem(abE,b.r,r1);gem(a.r,bbC,r2);gem(abC,bbC,r3);
 for(int i=0;i<n*n;i++){assert(isfinite(r.c[i])&&isfinite(r1[i]+r2[i]+r3[i]));r.r[i]=nextafter((r1[i]+r2[i]+1e-12*r3[i])*(1+1e-12)+1e-290,INFINITY);}
 return r;
}
M ma(M const&a,M const&b){
 M c(n);for(int i=0;i<n*n;i++){c.c[i]=a.c[i]+b.c[i];c.r[i]=nextafter((a.r[i]+b.r[i]+1e-15*(abs(a.c[i])+abs(b.c[i])))*(1+1e-15)+1e-290,INFINITY);}return c;}
MK mmk(MK const&a,MK const&b){MK c;c.p=mm2(a.p,b.p);c.k=ma(mm2(a.p,b.k),mm2(a.k,b.p));return c;}
K tr(MK &a){K x{};for(int i=0;i<n;i++)x=add(x,{Mp(a.p,i*n+i),Mp(a.k,i*n+i)});return x;}
int main(int argc,char **argv){
 ifstream f(argv[1]);f>>n;int L=atoi(argv[2]);assert(L>=1&&L<=10);
 vector<I>u(n),r(n),w(n);for(int i=0;i<n;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));
 vector<vector<V>>D(12,vector<V>(n));vector<K>P2(n);
 int off=0,m0=-1;
 for(int j=0;j<12;j++){
  int h,d,e,b;f>>h>>d>>e>>b;off+=h;assert(!d&&!e);
  vector<array<int,4>>A(b);for(auto &p:A)for(int &x:p)f>>x;
  for(auto a:A)if(a[1]||a[2]){assert(m0==-1);m0=j;assert((a==array<int,4>{7,1,3,1}));}
  for(int i=0;i<n;i++){
    V x=ext(h,d,e,u[i],r[i]);K f0;int cnt=0;
    for(auto p:A)if(p[1]||p[2]){
     cnt++;auto x=F(sq(I(p[0])+I(p[3])*u[i])+sq(r[i]));
     f0=size({x[4],x[5]},I(8)*sq(r[i])/I(3));
    }else x=vp(x,un(p[0],p[1],p[2],p[3],u[i],r[i]));
    if(cnt){assert(cnt==1);P2[i]=prod(x.p,f0);x=vp(x,un(7,1,3,1,u[i],r[i]));}
    D[j][i]=x;
  }
 }
 int a,b,ns,y,q;f>>a>>b>>ns>>y>>q;assert(ns==3&&m0==q);
 vector<vector<vector<K>>> ker(9);
 for(int h:{6,8}){ker[h].assign(L+1,vector<K>(n*n));
  for(int l=0;l<=L;l++)for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
    K q=kern(h,l,u[i],u[j],r[i],r[j]);ker[h][l][i*n+j]=ker[h][l][j*n+i]=q;
  }
 }
 for(int s=0;s<ns;s++){
  int j,z,h;f>>j>>z>>h;
  for(int i=0;i<n;i++){
   K b{};for(int k=0;k<n;k++)b=add(b,size(prod(ker[h][0][i*n+k],D[j][k].p),w[k]));D[z][i]=vp(D[z][i],{b,{},{}});
  }
 }
 vector<int> v[3],ht[3];for(int p=0;p<3;p++){
  int k;f>>k;v[p].resize(k);ht[p].resize(k-1);for(int&j:v[p])f>>j;for(int&j:ht[p])f>>j;
  assert(v[p].front()==a&&v[p].back()==b);
 }
 assert(v[0].size()==5&&v[0][1]==q&&v[0][2]==y);
 auto withrows=[&](vector<K> const& Z,int j){
  MK E(n);for(int i=0;i<n;i++)for(int l=0;l<n;l++){
   K z=Z[i*n+l];if(j>=0)z=prod(z,size(D[j][i].p,w[i]));setj(E,i*n+l,z);
  }return E;
 };
 auto withrows2=[&](MK const&Z,int j){
  MK E(n);for(int i=0;i<n;i++)for(int l=0;l<n;l++){int d=i*n+l;
   K z={Mp(Z.p,d),Mp(Z.k,d)};setj(E,d,prod(z,size(D[j][i].p,w[i])));
  }return E;
 };
 I fac[64];fac[0]=I(1);for(int i=1;i<64;i++)fac[i]=fac[i-1]*I(i);
 auto gaunt=[&](int p,int q,int l){
  if(abs(p-q)>l||p+q<l||(p+q+l)%2)return I(0);
  int g=(p+q+l)/2;I t=fac[g]/(fac[g-p]*fac[g-q]*fac[g-l]);
  return sq(t)*fac[2*(g-p)]*fac[2*(g-q)]*fac[2*(g-l)]/fac[2*g+1];
 };
 vector<vector<K>> U[2];for(auto &u:U)u.assign(L+1,vector<K>(n*n));
 for(int p=1;p<=2;p++)for(int l=0;l<=L;l++){
  MK F(n);
  for(int e=0;e<(int)ht[p].size();e++){
   auto E=withrows(ker[ht[p][e]][l],e?v[p][e]:-1);
   if(e==0)F=std::move(E);else F=mmk(F,E);
  }
  for(int i=0;i<n*n;i++)U[p-1][l][i]={Mp(F.p,i),Mp(F.k,i)};
 }
 vector<vector<K>> Long(L+1,vector<K>(n*n));
 for(int l=0;l<=L;l++){
  vector<K> B(n*n);
  for(int p=0;p<=L;p++)for(int k=abs(l-p);k<=min(l+p,L);k+=2){
   I c=gaunt(p,k,l)*I((2*p+1)*(2*k+1));
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)
    B[i*n+j]=add(B[i*n+j],size(prod(U[0][p][j*n+i],U[1][k][j*n+i]),c));
  }
  // Open long arm y->z->B->A->q, actual B*A radial pair closure.
  MK X=withrows(ker[6][l],-1);X=mmk(X,withrows(ker[8][l],v[0][3]));
  X=mmk(X,withrows(B,b));
  X=mmk(X,withrows(ker[8][l],a));
  for(int i=0;i<n*n;i++)Long[l][i]={Mp(X.p,i),Mp(X.k,i)};
 }
 vector<array<K,4>> F0(n); // base, first dipole, second scalar, second quadrupole
 for(int l=0;l<=L;l++)for(int d=max(0,l-2);d<=min(L,l+2);d++){
  I c0=gaunt(l,d,0),c1=gaunt(l,d,1),c2=gaunt(l,d,2);
  I scale=I((2*l+1)*(2*d+1));c0=c0*scale;c1=c1*scale;c2=c2*scale;
  for(int i=0;i<n;i++){
   array<K,4>X{};
   for(int j=0;j<n;j++){
    K z=size(prod(Long[l][i*n+j],ker[6][d][i*n+j]),w[j]);
    if(l==d){X[0]=add(X[0],prod(z,D[q][j].p));X[2]=add(X[2],prod(z,D[q][j].s));}
    if(abs(l-d)==1)X[1]=add(X[1],prod(z,D[q][j].a));
    if((l+d)%2==0&&l+d>=2)X[3]=add(X[3],prod(z,P2[j]));
   }
   for(int k=0;k<4;k++)F0[i][k]=add(F0[i][k],prod(size(X[k],k==0||k==2?c0:k==1?c1:c2),D[y][i].p));
  }
 }
 cout<<setprecision(22);
 auto o=[](int f,int l,int i,K x){
  cout<<f<<","<<l<<","<<i<<","<<x.a.a<<","<<x.a.b<<","<<x.b.a<<","<<x.b.b<<endl;
 };
 // Lower-level anchored exact value and then the finite Bernstein payload.
 for(int k=0;k<4;k++){
  int l=k==0||k==2?0:k==1?1:2;int deg=24-l;
  o(k,l,-1,F0[n/2][k]); // u=0 exact node, source angular coefficient
  vector<K>A(deg+1);
  for(int i=0;i<n;i++){
   I x=(I(1)+u[i])/I(2),y=(I(1)-u[i])/I(2),xx[25],yy[25];
   xx[0]=yy[0]=I(1);for(int j=1;j<=deg;j++){xx[j]=xx[j-1]*x;yy[j]=yy[j-1]*y;}
   I rpow=l==0?I(1):l==1?r[i]:sq(r[i]);K s=size(F0[i][k],w[i]*rpow/I(2*l+1));
   I bin(1);for(int j=0;j<=deg;j++){
    A[j]=add(A[j],size(s,bin*xx[j]*yy[deg-j]));if(j<deg)bin=bin*I(deg-j)/I(j+1);
   }
  }
  for(int i=0;i<=deg;i++)o(k,l,i,A[i]);
 }
 // Restore exact removed physical fixed unary as an independent old-law check.
 K Z{},S{};
 for(int i=0;i<n;i++){
  auto v=F(I(50)+I(14)*u[i]);K A=size({v[0],v[1]},w[i]);
  Z=add(Z,prod(F0[i][0],A));S=add(S,prod(F0[i][2],A));
 }
 o(4,0,0,Z);o(4,0,1,S);
 cerr<<"k_offset="<<off<<"; power 256^-13; existing detached theta with literal E removed"<<endl;
}
