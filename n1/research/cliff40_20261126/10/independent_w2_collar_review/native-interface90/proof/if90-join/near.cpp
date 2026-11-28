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
struct Node{int par,leg,h,added;vector<int> children;vector<Loc> local;};
int main(int argc,char **argv){
 assert(argc==11);
 ifstream fq(argv[9]); I uq=read(fq),rq=root(I(1)-sq(uq)); bool legacy=atoi(argv[10]);int mask=atoi(argv[3]);assert(mask==7);
 ifstream f(argv[1]);int S,C;f>>n>>S>>C;int L=atoi(argv[2]);assert(L>=2&&L<=13&&S==48&&C==11);
 vector<I> u(n),r(n),w(n);for(int i=0;i<n;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));vector<Node> Vv(S);

  ifstream rf(argv[4]),rg(argv[5]),rh(argv[6]),ri(argv[7]),rj(argv[8]);vector<K> rank(25),rank2(25),rank3(25),rankx(25),rankxp(25);
  for(auto &z:rank){z.a=read(rf);z.b=read(rf);}
  for(auto &z:rank2){z.a=read(rg);z.b=read(rg);}
  for(auto &z:rank3){z.a=read(rh);z.b=read(rh);}
  for(auto &z:rankx){z.a=read(ri);z.b=read(ri);}
  for(auto &z:rankxp){z.a=read(rj);z.b=read(rj);}
  auto rb0=[&](I u,vector<K> const& rank){
   I x=(I(1)+u)/I(2),y=(I(1)-u)/I(2),a[25],b[25],cf(1);a[0]=b[0]=I(1);
   for(int j=1;j<=24;j++){a[j]=a[j-1]*x;b[j]=b[j-1]*y;}
   K w;for(int j=0;j<=24;j++){w=add(w,size(rank[j],cf*a[j]*b[24-j]));if(j<24)cf=cf*I(24-j)/I(j+1);}return w;
  };

 int offset=0;
 auto radial=[&](int id,I ui,I ri){
  K rr;
  for(int j=0;j<n;j++){
   K q=ej({3,0,0},u[j],I(0),false).p;
   if(id==23){auto b=legacy?fx(3,0,0,1,u[j],r[j]).z:size(kern(2,0,u[j],uq,r[j],rq),I(256));q=prod(q,prod(b,fx(5,0,0,-1,u[j],r[j]).z));}
   else {assert(id==15);auto f3=fx(3,0,0,1,u[j],r[j]).z;auto f7=fx(7,0,0,1,u[j],r[j]).z;q=prod(q,prod(f3,prod(f7,prod(f7,f7))));}
   auto h6=kern(6,0,ui,u[j],ri,r[j]);
   rr=add(rr,size(prod(q,h6),I(256)*w[j])); // revert arithmetic kernel divisor; actual new edge unscaled.
  }
  return rr;
 };
 for(int j=0;j<S;j++){
  auto &z=Vv[j];f>>z.par>>z.leg>>z.h>>z.added;
  if(z.par>=0){assert(z.par>j);Vv[z.par].children.push_back(j);}
  if(z.leg>=0)continue;
  int h,d,e,t;f>>h>>d>>e>>t;offset+=h;
  vector<array<int,4>> A(t);for(auto& p:A)for(int& h:p)f>>h;
  bool change=(j==23||j==15||j==46);
  if(change){assert(d==0&&e==0&&std::count(A.begin(),A.end(),array<int,4>{7,0,0,1})==3);A.erase(std::find(A.begin(),A.end(),array<int,4>{7,0,0,1}));}
  if(j==23){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==44){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==3);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==44){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==30){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==21){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}
  for(int i=0;i<n;i++){
   Loc q=ex(h,d,e,u[i],r[i]);for(auto p:A)q=pro(q,fx(p[0],p[1],p[2],p[3],u[i],r[i]));if(j==23)q.z=prod(q.z,radial(j,u[i],r[i]));if(j==44)q.z=prod(q.z,rb0(u[i],rank));if(j==30)q.z=prod(q.z,rb0(u[i],rank2));if(j==23)q.z=prod(q.z,rb0(u[i],rank3));if(j==44)q.z=prod(q.z,rb0(u[i],rankxp));z.local.push_back(q);
  }
 }
 vector<int> cyc(C),bond(C);for(int &i:cyc)f>>i;for(int &i:bond)f>>i;int rd,rc,rb;f>>rd>>rc>>rb;int ra=C-1;assert(0<=rd&&rd<rb&&rb<rc&&rc<ra);
 vector<vector<vector<K>>> kernels(9),bounds[4];
 for(auto &a:bounds)a.resize(9);
 for(int h:{2,6,8}){
  kernels[h].assign(L+1,vector<K>(n*n));for(auto &a:bounds)a[h].assign(L+1,vector<K>(n));
  I U[4]={I(1),I(3)/I(5),I(3)/I(5),I(-3)/I(5)};
  I R[4]={I(0),I(4)/I(5),I(4)/I(5),I(4)/I(5)};
  for(int l=0;l<=L;l++)for(int i=0;i<n;i++){
   for(int a=0;a<4;a++){
    if(a==0&&l>0)continue;
    bounds[a][h][l][i]=size(kern(h,l,U[a],u[i],R[a],r[i]),I((a==2&&l%2?-1:1)*(2*l+1)));
   }
   for(int j=0;j<=i;j++){auto k=kern(h,l,u[i],u[j],r[i],r[j]);kernels[h][l][i*n+j]=kernels[h][l][j*n+i]=k;}
  }
 }
 vector<vector<int>> tree(S);
 auto message=[&](int tagA,int tagD,int tagB,int tagC){
  vector<vector<Y>> D(S);vector<int> outer(S,-1);
  auto shift=[&](int l,int dl){return I(dl==1?l+1:l)/I(2*l+1);};
  for(int j=0;j<S;j++){
   auto &z=Vv[j];int h=z.h;auto &out=D[j];out.resize((L+3)*n);
   if(z.leg>=0){
    int a=z.leg==0?tagA:z.leg==1?tagD:z.leg==2?tagB:tagC;outer[j]=(z.leg==1?3:z.leg>=2?1:-1);
    for(int l=0;l<=(outer[j]>=0?outer[j]:L);l++)for(int i=0;i<n;i++)out[l*n+i].z=bounds[a][h][l][i];
    continue;
   }
   vector<Y> Q((L+3)*n),V((L+1)*n);
   assert(z.children.size()<=1);
   if(!z.children.empty())outer[j]=outer[z.children[0]];
   if(z.children.empty())for(int i=0;i<n;i++)V[i].z={I(1),I(0)};
   else copy_n(D[z.children[0]].begin(),(L+1)*n,V.begin());
   for(int l=0;l<=(outer[j]>=0?outer[j]:L);l++)for(int i=0;i<n;i++){
    auto a=V[l*n+i];auto x=z.local[i];int t=l*n+i;
    Q[t]=ya(Q[t],yf(a,x.z));Q[t].ss=add(Q[t].ss,prod(a.z,x.q));
    if(outer[j]>=0)continue;
    Y lin{{},prod(a.z,x.a),size(prod(a.s,x.a),I(2))};K quad=prod(a.z,x.t);
    for(int dl:{-1,1}){
     int m=l+dl;if(m<0)continue;I b=shift(l,dl);
     Q[m*n+i]=ya(Q[m*n+i],ym(lin,b));
     for(int dd:{-1,1}){int z=m+dd;if(z>=0)Q[z*n+i].ss=add(Q[z*n+i].ss,size(quad,b*shift(m,dd)));}
    }
   }
   if(z.par<0){out.swap(Q);continue;}
   for(int l=0;l<=(outer[j]>=0?outer[j]:L);l++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
    out[l*n+i]=ya(out[l*n+i],yf(Q[l*n+j],size(kernels[h][l][i*n+j],w[j])));
  }
  return D;
 };
 auto D0=message(0,0,0,0);

 assert(rb==5&&rc==8&&cyc[rb]==46&&cyc[rc]==15);
 assert(bond[5]==6&&bond[6]==6&&bond[7]==6);
 auto internal=[&](bool fresh,int k){
   if(!fresh)return Vv[cyc[k]].local;
   vector<Loc> out(n);
   for(int i=0;i<n;i++){
    Loc z=pro(pro(fx(3,0,0,1,u[i],r[i]),fx(7,0,0,1,u[i],r[i])),fx(7,0,0,1,u[i],r[i]));
    auto e=ej({3,0,0},u[i],I(0),false).p;
    z.z=prod(z.z,e);out[i]=z;
   }
   return out;
 };
 auto middle=[&](int l) {
  MK A(n),B(n);
  for(int i=0;i<n;i++){
    K g=ej({5,0,0},u[i],I(0),false).p;
    g=prod(g,size(kern(8,0,u[i],uq,r[i],rq),I(256)*w[i]));
    for(int j=0;j<n;j++){
      setj(A,i*n+j,size(kernels[8][l][i*n+j],I(256)));
      setj(B,i*n+j,prod(g,size(kernels[8][l][i*n+j],I(256))));
    }
  }
  return mmk(A,B);
 };
 auto arc=[&](bool fresh,int l){
   MK M(n);auto x=internal(fresh,6),y=internal(fresh,7);
   MK C=legacy?MK(n):middle(l);
   for(int e=0;e<3;e++){
    MK X(n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
     K p=kernels[6][l][i*n+j];
     if(!legacy&&e==1){int k=i*n+j; p=size({Mp(C.p,k),Mp(C.k,k)},I(1)/I(256));}
     if(fresh)p=size(p,I(256));
     if(e==1)p=prod(p,size(x[i].z,w[i]));
     if(e==2)p=prod(p,size(y[i].z,w[i]));
     setj(X,i*n+j,p);
    }
    if(e==0)M=std::move(X);else M=mmk(M,X);
   }
   return M;
 };
 vector<vector<K>> oldArc(L+1,vector<K>(n*n)),newArc(L+1,vector<K>(n*n));
 for(int l=0;l<=L;l++){
   auto a=arc(false,l),b=arc(true,l);
   for(int k=0;k<n*n;k++){oldArc[l][k]={Mp(a.p,k),Mp(a.k,k)};newArc[l][k]={Mp(b.p,k),Mp(b.k,k)};}
 }
 I fact[40];fact[0]=I(1);for(int k=1;k<40;k++)fact[k]=fact[k-1]*I(k);
 vector<MK> bridge;
 for(int l=0;l<=L;l++){
   vector<K> abc(n*n);bridge.emplace_back(n);
   for(int p=0;p<=L;p++)for(int q=0;q<=L;q++){
    int a=l+p+q,g=a/2;
    if(a%2||g<l||g<p||g<q)continue;
    I f=fact[g]/(fact[g-l]*fact[g-p]*fact[g-q]);
    f=sq(f)*fact[2*(g-l)]*fact[2*(g-p)]*fact[2*(g-q)]/fact[2*g+1];
    f=f*I((2*p+1)*(2*q+1));
    for(int k=0;k<n*n;k++)abc[k]=add(abc[k],size(prod(oldArc[p][k],newArc[q][k]),f));
   }
   for(int k=0;k<n*n;k++)setj(bridge.back(),k,abc[k]);
 }
 auto path=[&](int start,int stop,int l){
  MK Z(n);int e=start;
  while(e!=stop){
   if(e==rb){
    MK X=bridge[l];
    if(e!=start){
     for(int i=0;i<n;i++)for(int j=0;j<n;j++){
      int k=i*n+j;K w0{Mp(X.p,k),Mp(X.k,k)};
      setj(X,k,prod(w0,size(D0[cyc[e]][i].z,w[i])));
     }
    }
    if(e==start)Z=std::move(X);else Z=mmk(Z,X);
    e=rc;continue;
   }
   MK X(n);int q=cyc[e],h=bond[e];
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    K p=kernels[h][l][i*n+j];
    if(e!=start)p=prod(p,size(D0[q][i].z,w[i]));
    setj(X,i*n+j,p);
   }
   if(e==start)Z=std::move(X);
   else Z=mmk(Z,X);
   e=(e+1)%C;
  }return Z;
 };
 vector<vector<K>> U(L+1,vector<K>(n*n));vector<MK> V,W,G;
 for(int l=0;l<=L;l++){
  MK X=path(ra,rd,l);G.push_back(path(rd,rb,l));V.push_back(path(rb,rc,l));W.push_back(path(rc,ra,l));
  for(int i=0;i<n*n;i++)U[l][i]={Mp(X.p,i),Mp(X.k,i)};
 }
 // Real orthonormal spherical harmonics in fixed m. Use exact zonal P_j(T_m)
 // with T_m operator multiplication by cos(theta); every diagonal m is retained.
 struct Term{int l,p,m;vector<I> c;};
 vector<Term> coeff;int cap=2*L+3;
 for(int m=0;m<=L;m++){
  vector<I>a(cap+1);
  for(int l=m+1;l<=cap;l++)a[l]=root(I(l*l-m*m)/I((2*l-1)*(2*l+1)));
  for(int l=m;l<=L;l++){
   vector<vector<I>> D(L+3,vector<I>(cap+1));D[0][l]=I(1);
   for(int j=0;j<L+2;j++)for(int k=m;k<cap;k++){
    I s=D[j][k+1]*a[k+1];if(k>m)s=s+D[j][k-1]*a[k];
    D[j+1][k]=(I(2*j+1)*s-(j==0?I(0):I(j)*D[j-1][k]))/I(j+1);
   }
   for(int p=max(m,l-5);p<=min(L,l+5);p++){
    Term t{l,p,m,vector<I>(L+3)};
    for(int j=0;j<=L+2;j++)if(j>=abs(l-p)&&j<=l+p&&(j+l+p)%2==0) t.c[j]=D[j][p];
    coeff.push_back(std::move(t));
   }
  }
 }
 auto angular=[&](int a,int b,int m){
   assert(abs(a-b)<=1);
   if(a==b)return I(1);int l=max(a,b);return root(I(l*l-m*m)/I((2*l-1)*(2*l+1)));
 };
 auto leftrows=[&](MK const&W,vector<Y> const&message,int mode){
  MK X(n);for(int i=0;i<n;i++){
   K q=size(message[mode*n+i].z,w[i]);
   for(int j=0;j<n;j++){int k=i*n+j;setj(X,k,prod(q,{Mp(W.p,k),Mp(W.k,k)}));}
  }return X;
 };
 int dim=L+1;auto idx=[&](int a,int b,int c){return (a*dim+b)*dim+c;};
 vector<vector<I>> angle(dim*dim*dim);
 for(auto const&T:coeff)angle[idx(T.m,T.l,T.p)]=T.c;

 assert(Vv[13].children==vector<int>{12} && Vv[13].h==6);
 int x=13, p=Vv[x].par; assert(p>=0&&Vv[p].par==cyc[rc]&&Vv[p].h==6);
 auto &A=D0[cyc[ra]];auto &Tail=D0[12];
 vector<vector<K>> Fwd(L+1),Back(L+1);
 for(int l=0;l<=L;l++){
  MK a=path(ra,rc,l), b=path(rc,ra,l);Fwd[l].resize(n*n);Back[l].resize(n*n);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   Fwd[l][i*n+j]={Mp(a.p,i*n+j),Mp(a.k,i*n+j)};
   Back[l][i*n+j]={Mp(b.p,j*n+i),Mp(b.k,j*n+i)};
  }
 }
 Y restored;
 cout<<setprecision(22);
 for(int ell=0;ell<=0;ell++){
  vector<Y> M(n*n);
  for(auto const&T:coeff){
   I dl=T.c[ell];if(dl.a==0&&dl.b==0)continue;
   vector<Y> fA(n);auto &fw=Fwd[T.l];auto &bk=Back[T.p];
   for(int i=0;i<n;i++)for(int j=0;j<=L+2;j++){
    I f=T.c[j];if(f.a==0&&f.b==0)continue;
    fA[i]=ya(fA[i],ym(A[j*n+i],f*w[i]));
   }
   const I d=dl*I(T.m?2:1);
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)M[i*n+j]=ya(M[i*n+j],yf(fA[i],size(prod(fw[i*n+j],bk[i*n+j]),d)));
  }

  auto step=[&](vector<Y> a,int fac){
   MK Z(n),S(n),B(n);for(int j=0;j<n*n;j++){setj(Z,j,a[j].z);setj(S,j,a[j].ss);}
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)setj(B,i*n+j,size(prod(Vv[fac].local[i].z,kernels[6][ell][i*n+j]),w[i]));
   Z=mmk(Z,B);S=mmk(S,B);
   for(int j=0;j<n*n;j++){a[j].z={Mp(Z.p,j),Mp(Z.k,j)};a[j].ss={Mp(S.p,j),Mp(S.k,j)};}return a;
  };
  M=step(M,cyc[rc]);M=step(M,p);
  for(int a0=0;a0<n;a0++){
  for(int j=0;j<n;j++){
   auto v=F(sq(I(7)+u[j])+sq(r[j]));K F7{v[0],v[1]},cut; I a;
   K local=Vv[x].local[j].z;
   K FF=prod(F7,F7);a=local.a/FF.a;cut={a,(local.b-a*FF.b)/FF.a};
   auto contact=yf(M[a0*n+j],prod(prod(Tail[j].z,cut),rb0(u[j],rankx)));
   auto x=ym(contact,w[j]);
   cout<<j<<","<<a0;for(auto q:{x.z,x.ss})cout<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b;cout<<endl;
  }

  }
 }
 cerr<<"near k center "<<offset<<endl;
}
