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
K xfer(int l,I u,I v,I r,I s){
 I x=u*v;
 K e=ej({1,0,0},x,I(0),false).p; // finite degree48 original exp(k uv)
 I a(1),rr=r*s,y=sq(rr);
 for(int j=0;j<l;j++)a=a*rr/I(2*j+3);
 K b{};
 for(int j=0;j<=12;j++){
  b=add(b,{a,I(l+2*j)*a});
  a=a*y/I((2*j+2)*(2*l+2*j+3));
 }
 return prod(e,b);
}

int main(int argc,char**argv){
 assert(argc==2 || argc==4); I u2=argc==4?I(atoi(argv[2]))/I(atoi(argv[3])):I(-3)/I(5), r2=root(I(1)-sq(u2));ifstream ff(argv[1]);int s,c0;ff>>n>>s>>c0;
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));
 vector<I> u(n),r(n),w(n);vector<K> A(n),B(n),C(n),Frow(n),Gprof(n),Tprof(n),Vprof(n);
 auto f7=[](I a){auto x=F(I(50)+I(14)*a);return K{x[0],x[1]};};
 auto ex0=[](int h,I a){return ej({h,0,0},a,I(0),false).p;};
 for(int i=0;i<n;i++){
  u[i]=read(ff);w[i]=read(ff);r[i]=root(I(1)-sq(u[i]));
  K q=f7(u[i]),q2=prod(q,q),q3=prod(q2,q);
  A[i]=size(prod(ex0(2,u[i]),q2),w[i]);
  B[i]=size(prod(ex0(3,u[i]),q3),w[i]); C[i]=size(prod(ex0(3,u[i]),q),w[i]);
  Frow[i]=size(prod(prod(ex0(4,u[i]),q2),size(kern(6,0,u2,u[i],r2,r[i]),I(256))),w[i]);
  Gprof[i]=size(prod(ex0(2,u[i]),q3),w[i]);
  Tprof[i]=size(prod(ex0(3,u[i]),q3),w[i]);
  Vprof[i]=size(ex0(5,u[i]),w[i]);
 }
 auto rd=[](MK const &X,int i){return K{Mp(X.p,i),Mp(X.k,i)};};
 auto diag=[&](MK const &X,vector<K> const &l,vector<K> const &r){
  MK Y(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)setj(Y,i*n+j,prod(prod(l[i],rd(X,i*n+j)),r[j]));return Y;
 };
 auto out=[](K q){cout<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b<<"\n";};
 cout<<setprecision(22);vector<K> id(n,{I(1),I(0)});
 vector<MK> HA,X;
 for(int l=0;l<=2;l++){
  MK H(n),Q(n);
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   auto h=size(kern(6,l,u[i],u[j],r[i],r[j]),I(256));auto x=xfer(l,u[i],u[j],r[i],r[j]);setj(H,i*n+j,h);setj(H,j*n+i,h);setj(Q,i*n+j,x);setj(Q,j*n+i,x);
  }
  HA.push_back(move(H));X.push_back(move(Q));
 }
 vector<vector<K>> W(5,vector<K>(n));int f7n[]={2,3,4,2,1}, expn[]={4,3,2,4,5};
 for(int j=0;j<5;j++)for(int i=0;i<n;i++){
  K q=f7(u[i]),z=ex0(expn[j],u[i]);for(int p=0;p<f7n[j];p++)z=prod(z,q);
  W[j][i]=size(z,w[i]);
 }
 MK L0=HA[0];for(int j=0;j<5;j++)L0=mmk(diag(L0,id,W[j]),HA[0]);
 for(int l=0;l<=1;l++)for(int a:{-1,1})for(int c:{-1,1}){
  I ua=I(3*a)/I(5),uc=I(3*c)/I(5),rr=I(4)/I(5);
  vector<K> U(n);for(int i=0;i<n;i++)U[i]=size(kern(6,l,ua,u[i],rr,r[i]),I(256));
  for(int j=0;j<4;j++){
   vector<K> V(n);
   for(int k=0;k<n;k++)for(int i=0;i<n;i++)V[i]=add(V[i],prod(prod(U[k],W[j][k]),rd(HA[l],k*n+i)));
   U=move(V);
  }
  K Y{};
  for(int i=0;i<n;i++)Y=add(Y,prod(prod(U[i],W[4][i]),size(kern(6,l,u[i],uc,r[i],rr),I(256))));
  cout<<"corridor,"<<l<<","<<a<<","<<c;out(Y);
 }
 vector<K> G(n);
 for(int i=0;i<n;i++){
  K x{};for(int j=0;j<n;j++)x=add(x,prod(rd(HA[0],i*n+j),Frow[j]));
  G[i]=prod(x,Gprof[i]);
 }
 // Exact shared-g radial covariance: form both arms before summing g.
 vector<K> M0(n*n),M1(n*n),Mflat(n*n);
 K GN{};vector<K> mean(n*n);
 for(int g=0;g<n;g++){
  vector<K> wV(n), t(n);
  for(int j=0;j<n;j++)t[j]=prod(Tprof[j],rd(HA[0],g*n+j));
  for(int i=0;i<n;i++){
   K q{};for(int j=0;j<n;j++)q=add(q,prod(rd(X[0],i*n+j),t[j]));
   wV[i]=prod(Vprof[i],q);
  }
  vector<MK> F;
  for(int l=0;l<=2;l++){auto J=mmk(diag(X[l],id,wV),X[l]);F.push_back(mmk(diag(HA[l],id,B),J));}
  GN=add(GN,G[g]);
  for(int j=0;j<n*n;j++){
   K a=rd(F[0],j),b=rd(F[1],j),c=rd(F[2],j);
   auto m=add(add(prod(a,a),size(prod(b,b),I(3))),size(prod(c,c),I(5)));
   M0[j]=add(M0[j],prod(G[g],m));
   M1[j]=add(M1[j],prod(G[g],add(size(prod(a,b),I(2)),size(prod(b,c),I(4)))));
   Mflat[j]=add(Mflat[j],prod(G[g],prod(a,a)));mean[j]=add(mean[j],prod(G[g],a));
  }
 }
 for(int e:{n/8,n/2,7*n/8}){
  int j=e*n+e;
  cout<<"coupled,"<<e<<",0,0";out(prod(Mflat[j],GN));
  cout<<"independent,"<<e<<",0,0";out(prod(mean[j],mean[j]));
 }
 for(int l=0;l<=1;l++){
  MK J(n);
  auto &a=l==0?M0:M1;
  for(int i=0;i<n*n;i++)setj(J,i,prod(a[i],rd(L0,i)));
  MK W=mmk(mmk(HA[l],diag(J,A,C)),HA[l]);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){cout<<"bank,"<<l<<","<<i<<","<<j;out(rd(W,i*n+j));}
 }
}
