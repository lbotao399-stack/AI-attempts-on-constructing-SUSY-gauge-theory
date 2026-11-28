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
 assert(argc==10); ifstream fq(argv[8]); I uq=read(fq),rq=root(I(1)-sq(uq)); bool legacy=atoi(argv[9]);
 ifstream f(argv[1]);f>>n;int L=atoi(argv[2]);assert(L>=5&&L<=10);
 vector<I>u(n),r(n),w(n);for(int i=0;i<n;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));
 vector<vector<V>>D(12,vector<V>(n));vector<K>P2(n);

  ifstream rf(argv[4]),rg(argv[5]),rh(argv[6]),ri(argv[7]);vector<K> rank(25),rank2(25),rank3(25),rankz(49);
  for(auto &z:rank){z.a=read(rf);z.b=read(rf);}
  for(auto &z:rank2){z.a=read(rg);z.b=read(rg);}
  for(auto &z:rank3){z.a=read(rh);z.b=read(rh);}
  for(auto &z:rankz){z.a=read(ri);z.b=read(ri);}
  auto rb0=[&](I u,vector<K> const& rank){
   I x=(I(1)+u)/I(2),y=(I(1)-u)/I(2),a[25],b[25],cf(1);a[0]=b[0]=I(1);
   for(int j=1;j<=24;j++){a[j]=a[j-1]*x;b[j]=b[j-1]*y;}
   K w;for(int j=0;j<=24;j++){w=add(w,size(rank[j],cf*a[j]*b[24-j]));if(j<24)cf=cf*I(24-j)/I(j+1);}return w;
  };

  auto rbZ=[&](I u,vector<K> const& rank){
   I x=(I(1)+u)/I(2),y=(I(1)-u)/I(2),a[49],b[49],cf(1);a[0]=b[0]=I(1);
   for(int j=1;j<=48;j++){a[j]=a[j-1]*x;b[j]=b[j-1]*y;}
   K w;for(int j=0;j<=48;j++){w=add(w,size(rank[j],cf*a[j]*b[48-j]));if(j<48)cf=cf*I(48-j)/I(j+1);}return w;
  };

 int off=0,m0=-1;
 for(int j=0;j<12;j++){
  int h,d,e,b;f>>h>>d>>e>>b;off+=h;assert(!d&&!e);
  vector<array<int,4>>A(b);for(auto &p:A)for(int &x:p)f>>x;
  for(auto a:A)if(a[1]||a[2]){assert(m0==-1);m0=j;assert((a==array<int,4>{7,1,3,1}));}
  if(j==7){auto a=array<int,4>{3,0,0,1};assert(std::count(A.begin(),A.end(),a)==1);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==8){auto a=array<int,4>{3,0,0,1};assert(std::count(A.begin(),A.end(),a)==1);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==8){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==3);A.erase(std::find(A.begin(),A.end(),a));}
  if(j==6){array<int,4> z{3,0,0,1};assert(std::count(A.begin(),A.end(),z)==1);A.erase(std::find(A.begin(),A.end(),z));}
  if(j==0){array<int,4> z{7,0,0,1};assert(std::count(A.begin(),A.end(),z)==2);A.erase(std::find(A.begin(),A.end(),z));}
  if(!legacy&&j==1){array<int,4> z{7,0,0,1};auto it=std::find(A.begin(),A.end(),z);assert(it!=A.end());A.erase(it);}
  for(int i=0;i<n;i++){
    V x=ext(h,d,e,u[i],r[i]);K f0;int cnt=0;
    for(auto p:A)if(p[1]||p[2]){
     cnt++;auto x=F(sq(I(p[0])+I(p[3])*u[i])+sq(r[i]));
     f0=size({x[4],x[5]},I(8)*sq(r[i])/I(3));
    }else x=vp(x,un(p[0],p[1],p[2],p[3],u[i],r[i]));
    if(cnt){assert(cnt==1);P2[i]=prod(x.p,f0);x=vp(x,un(7,1,3,1,u[i],r[i]));}
    if(!legacy&&j==1){assert(cnt==0);x=vp(x,{size(kern(6,0,u[i],uq,r[i],rq),I(256)),{},{}});}
    if(j==8)x.p=prod(x.p,prod(rb0(u[i],rank),rb0(u[i],rank2)));if(j==7)x.p=prod(x.p,rb0(u[i],rank3));D[j][i]=x;
  }
 }
 int a,b,ns,y,q;f>>a>>b>>ns>>y>>q;assert(ns==3&&m0==q);
 vector<vector<vector<K>>> ker(9);
 for(int h:{2,6,8}){ker[h].assign(L+1,vector<K>(n*n));
  for(int l=0;l<=L;l++)for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
    K q=kern(h,l,u[i],u[j],r[i],r[j]);ker[h][l][i*n+j]=ker[h][l][j*n+i]=q;
  }
 }
 for(int s=0;s<ns;s++){
  int l,z,h;f>>l>>z>>h;assert(h==6&&l==(s==0?1:s-1==0?0:2)&&z==(s==0?0:s==1?2:7));
  if(s)continue;
  for(int i=0;i<n;i++){
   K b{};for(int k=0;k<n;k++)b=add(b,size(prod(ker[h][0][i*n+k],D[l][k].p),w[k]));D[z][i]=vp(D[z][i],{b,{},{}});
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

 auto from=[&](vector<K> const&A){MK x(n);for(int i=0;i<n*n;i++)setj(x,i,A[i]);return x;};
 auto wm=[&](MK const& a,vector<K> const& x){MK b(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int k=i*n+j;setj(b,k,prod(x[i],{Mp(a.p,k),Mp(a.k,k)}));}return b;};
 auto wc=[&](MK const& a,vector<K> const& x){MK b(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int k=i*n+j;setj(b,k,prod(x[j],{Mp(a.p,k),Mp(a.k,k)}));}return b;};
 auto pd=[&](int i){vector<K> x(n);for(int j=0;j<n;j++)x[j]=size(D[i][j].p,w[j]);return x;};
 MK mid=from(ker[6][0]);
 auto hinge=[&](int four){
  vector<K> wt(n);
  for(int i=0;i<n;i++){
   auto e=ej({four?2:4,0,0},u[i],I(0),false).p;
   if(!four)e.b=add(e,{I(0),I(4)*e.a}).b; // original first hinge centered +4 only.
   K f=un(7,0,0,1,u[i],r[i]).p;
   K g=prod(f,f);if(four)g=prod(g,g);
   wt[i]=size(prod(e,g),w[i]);
  }
  MK F=mmk(mid,wm(mid,wt)); // both existing ker convenience scales; explicitly restore.
  for(int i=0;i<n*n;i++)setj(F,i,size({Mp(F.p,i),Mp(F.k,i)},I(256*256)));
  return F;
 };

 vector<K> wt(n);
 for(int i=0;i<n;i++)wt[i]=size(prod(ej({2,0,0},u[i],I(0),false).p,prod(un(3,0,0,1,u[i],r[i]).p,un(5,0,0,-1,u[i],r[i]).p)),w[i]);
 MK Third=mmk(mid,wm(from(ker[2][0]),wt));
 {MK V(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int a=i*n+j,b=j*n+i;setj(V,b,size({Mp(Third.p,a),Mp(Third.k,a)},I(65536)));}Third=std::move(V);}
 MK Old=hinge(0);
 MK Stem=mmk(wc(mid,pd(2)),mid); // z -> d -> c, d is node 2.
 vector<K>S(n),zd=pd(0);
 for(int j=0;j<n;j++)for(int i=0;i<n;i++){
  int k=i*n+j;K r=prod(zd[i],rbZ(u[i],rankz));
  S[j]=add(S[j],prod(r,{Mp(Stem.p,k),Mp(Stem.k,k)}));
 }

 vector<MK> H,A1,A2,BB,sleft,sright;
 vector<vector<K>> U(L+1,vector<K>(n*n));
 for(int l=0;l<=L;l++){
   MK X(n);
   for(int e=0;e<4;e++){
    auto E=withrows(ker[ht[1][e]][l],e?v[1][e]:-1);
    if(e==0)X=std::move(E);else X=mmk(X,E);
   }
   for(int k=0;k<n*n;k++)U[l][k]={Mp(X.p,k),Mp(X.k,k)};
   A1.push_back(mmk(withrows(ker[6][l],-1),withrows(ker[8][l],v[0][3]))); // y to B
   A2.push_back(withrows(ker[8][l],a)); // A to mark.
   sleft.push_back(withrows(ker[8][l],-1));
   sright.push_back(withrows(ker[8][l],-1));
 }
 cout<<setprecision(22);
 int step=argc>=4?atoi(argv[3]):1;assert(step>=1);
 for(int i=0;i<n;i++){
  if(i%step&&i!=n/2)continue;
  vector<K> wp(n),wy(n),yy=pd(y);
  for(int j=0;j<n;j++){
   int k=i*n+j;wp[j]=prod(size(D[v[2][1]][j].p,w[j]),S[j]);
   wy[j]=prod(yy[j],{Mp(Old.p,k),Mp(Old.k,k)});
  }
  vector<vector<K>> V(L+1,vector<K>(n*n));
  for(int ell=0;ell<=L;ell++){
   auto X=mmk(sleft[ell],wm(sright[ell],wp));
   for(int k=0;k<n*n;k++)V[ell][k]={Mp(X.p,k),Mp(X.k,k)};
  }
  vector<K> result(n),curve(n);
  for(int ell=0;ell<=L;ell++){
   vector<K> W(n*n);
   for(int p=0;p<=L;p++)for(int m=abs(ell-p);m<=min(L,ell+p);m+=2){
    I coef=gaunt(p,m,ell)*I((2*p+1)*(2*m+1));
    for(int j=0;j<n;j++)for(int k=0;k<n;k++)W[j*n+k]=add(W[j*n+k],size(prod(V[m][k*n+j],U[p][k*n+j]),coef));
   }
   auto X=mmk(mmk(A1[ell],wm(from(W),pd(b))),A2[ell]);
   for(int j=0;j<n;j++)for(int k=0;k<n;k++){
    int t=j*n+k;K p=prod({Mp(X.p,t),Mp(X.k,t)},ker[6][ell][t]);
    K z=size(prod(p,wy[j]),I(2*ell+1)*w[k]);
    result[j]=add(result[j],prod(z,D[q][k].p));curve[j]=add(curve[j],prod(z,D[q][k].s));
   }
  }

  for(int a=0;a<n;a++){
   K zr{},sr{};
   for(int j=0;j<n;j++){
    int t=j*n+a;K g{Mp(Third.p,t),Mp(Third.k,t)};
    zr=add(zr,prod(result[j],g));sr=add(sr,prod(curve[j],g));
   }
   cout<<i<<","<<a<<","<<zr.a.a<<","<<zr.a.b<<","<<zr.b.a<<","<<zr.b.b<<","<<sr.a.a<<","<<sr.a.b<<","<<sr.b.a<<","<<sr.b.b<<"\n";
  }
 }
 cerr<<"center "<<off+4<<" ; raw divisor 256^13\n";
}
