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
int n;I Mp(M &m,int i){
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
struct Node{int par,leg,h,added;vector<int> children;vector<V> local;};
int main(int argc,char **argv){
 ifstream f(argv[1]);int nr,S,C;f>>nr>>S>>C;n=nr+2;int L=atoi(argv[2]),states=atoi(argv[3]);assert(L>=1&&L<=4&&S==48&&C==11&&(states==4||states==16));
 vector<I> u(n),r(n),w(n);for(int i=0;i<nr;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 u[nr]=I(1);u[nr+1]=I(-1);
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));vector<Node> Vv(S);
 int offset=0,nt=0;
 for(int j=0;j<S;j++){
  auto &z=Vv[j];f>>z.par>>z.leg>>z.h>>z.added;nt+=z.added;
  if(z.par>=0){assert(z.par>j);Vv[z.par].children.push_back(j);}
  if(z.leg>=0)continue;
  int h,d,e,t;f>>h>>d>>e>>t;offset+=h;
  vector<array<int,4>> A(t);for(auto& p:A)for(int& h:p)f>>h;
  for(int i=0;i<n;i++){
   V q=ext(h,d,e,u[i],r[i]);for(auto p:A)q=vp(q,un(p[0],p[1],p[2],p[3],u[i],r[i]));z.local.push_back(q);
  }
 }
 assert(nt==2);
 vector<int> cycle(C),bond(C);for(int &i:cycle)f>>i;for(int &i:bond)f>>i;
 vector<vector<vector<K>>> kernels(9);
 vector<bool> seen(9);for(auto&z:Vv)seen[z.h]=true;for(int h:bond)seen[h]=true;
 for(int h:{2,6,8})if(seen[h]){
  kernels[h].assign(L+1,vector<K>(n*n));
  for(int l=0;l<=L;l++)for(int i=0;i<n;i++)for(int j=0;j<=i;j++){auto k=kern(h,l,u[i],u[j],r[i],r[j]);kernels[h][l][i*n+j]=kernels[h][l][j*n+i]=k;}
 }
 cout<<setprecision(22);
 for(int state=0;state<states;state++){
  vector<vector<V>> Dt(S);
  for(int j=0;j<S;j++){
   auto const&z=Vv[j];int h=z.h;auto &v=Dt[j];
   if(z.leg>=0){
    int p=nr+(state>>z.leg&1);v.resize(n);
    for(int i=0;i<n;i++)v[i].p=kernels[h][0][i*n+p];
    continue;
   }
   vector<V> D=z.local;for(int a:z.children)for(int i=0;i<n;i++)D[i]=vp(D[i],Dt[a][i]);
   if(z.par<0){v.swap(D);continue;}
   v.resize(n);
   for(int i=0;i<n;i++)for(int a=0;a<nr;a++){
    V temp{prod(kernels[h][0][i*n+a],D[a].p),prod(kernels[h][1][i*n+a],D[a].a),prod(kernels[h][0][i*n+a],D[a].s)};
    v[i]=va(v[i],vm(temp,w[a]));
   }
  }
  for(int old=0;old<=1;old++)for(int l=0;l<=(old?0:L);l++){
   MK Z(n),S0(n);
   for(int e=0;e<C;e++){
    int j=cycle[e],h=bond[e];MK X(n),Y(n);
    for(int a=0;a<n;a++)for(int b=0;b<n;b++){
     auto const&d=Dt[j][a];I mu=(old&&Vv[j].added)?I(a==nr):w[a];
     K p=size(kernels[h][l][a*n+b],mu);int k=a*n+b;setj(X,k,prod(p,d.p));
     if(e+1==C)setj(Y,k,prod(p,d.s));
    }
    if(e+1==C){S0=mmk(Z,Y);Z=mmk(Z,X);}
    else if(e==0)Z=std::move(X);
    else Z=mmk(Z,X);
   }
   auto a=size(tr(Z),I(2*l+1)),b=size(tr(S0),I(2*l+1));cout<<state<<","<<old<<","<<l;
   for(auto v:{a,b})cout<<","<<v.a.a<<","<<v.a.b<<","<<v.b.a<<","<<v.b.b;cout<<"\n";
  }
 }
 cerr<<"k_offset="<<offset<<" branches+cycle, common raw binary scale"<<endl;
}
