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
K trv(array<MK const*,8> const&vec){
 MK a=mmk(*vec[0],*vec[1]);for(int j=2;j<8;j++)a=mmk(a,*vec[j]);return tr(a);
}
struct Ker{K l,d,s;};
Ker kern(int l,I h,I ra,I zz,int tagd,int tage){
 I g=sq(h)+ra;I gm[28]{};I q(1);for(int z=1;z<=l;z++)q=q*I(z)/I(2*z+1);gm[l]=q;
 for(int m=l;m+2<28;m+=2)gm[m+2]=gm[m]*I((m+1)*(m+2))/I((m+2-l)*(m+l+3));
 I a[25],b[25];a[0]=b[0]=I(1);for(int t=1;t<=24;t++){a[t]=a[t-1]*g;b[t]=b[t-1]*zz;}
 Ker A{};
 for(int p=0;p<=24;p++){
  I B(1),x{},tp{};
  for(int m=0;m<=p;m++){
   I t=B*a[p-m]*b[m];x=x+t*gm[m];if(p<=22 && tagd)tp=tp+t*(ra*gm[m]+zz*gm[m+1]);B=B*I(p-m)/I(m+1);
  }
  I v=c[p]*x;A.l=add(A.l,{v,I(2*p)*v});
  if((tagd||tage)&&p<24){
   I y=c[p+1]*I(p+1)*x;K yk{y,I(2*(p+1))*y};
   A.d=add(A.d,yk); A.s=add(A.s,size(yk,I(2*tagd*tagd)-I(2*tage)*h));
  }
  if(tagd&&p<23){
    I y=c[p+2]*I(4*tagd*tagd*(p+1)*(p+2))/I(3)*tp;A.s=add(A.s,{y,I(2*(p+2))*y});
  }
 }
 return A;
}
struct Edge{MK b,a,s;Edge(int n):b(n),a(n),s(n){}};
struct End{MK dl,dr,dbl,dbr,ss;End(int n):dl(n),dr(n),dbl(n),dbr(n),ss(n){}};
int main(int argc,char**argv){
 ifstream f(argv[1]);f>>n;int nr=n++;int L=atoi(argv[2]),mode=argc>3?atoi(argv[3]):0;assert(L>=1&&L<=5);
 vector<I> u(n),r(n),w(n);for(int i=0;i<nr;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));} u[nr]=I(1); r[nr]=I(0); w[nr]=I(1);
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));
 vector<vector<V>> D(20,vector<V>(n));int offset=0;
 vector<bool> active(20);
 for(int d=0;d<20;d++){
  int h,a,b,m;f>>h>>a>>b>>m;offset+=h;
  vector<array<int,4>> unaries(m);for(auto&x:unaries)for(int &y:x)f>>y;
  if(mode) {a=b=0;for(auto&x:unaries)x[1]=x[2]=0;}
  for(int i=0;i<n;i++){
   auto v=ext(h,a,b,u[i],r[i]);for(auto x:unaries)v=vp(v,un(x[0],x[1],x[2],x[3],u[i],r[i]));D[d][i]=v;
  }
  active[d]=a||b;for(auto x:unaries)active[d]=active[d]||x[1]||x[2];
 }
 struct S{int h,z,l,m;};
 vector<S> stars;
 int ns;f>>ns;for(int t=0;t<ns;t++){S s;f>>s.h>>s.z>>s.l>>s.m;stars.push_back(s);}
 int C[8],H[8],tagd,tage;for(auto&i:C)f>>i;for(auto&i:H)f>>i;f>>tagd>>tage;
 int held[20];for(int &x:held)f>>x;assert(f.good());
 auto wt=[&](int a,int i){return (held[a]?(i==nr):(i<nr))?w[i]:I(0);};
 vector<W> B(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)B[i*n+j]=bond01(u[i],u[j],r[i],r[j]);
 for(auto [h,k,l,m]:stars){
  offset+=h+3;vector<V> newhub(n);
  for(int i=0;i<nr;i++){
   V lv{},mv{};for(int j=0;j<n;j++){lv=va(lv,vm(xv(B[i*n+j],D[l][j]),wt(l,j)));mv=va(mv,vm(xv(B[i*n+j],D[m][j]),wt(m,j)));}
   V ax=vm(vp(ext(h,0,0,u[i],r[i]),vp(lv,mv)),w[i]);
   for(int j=0;j<n;j++)newhub[j]=va(newhub[j],xv(B[i*n+j],ax));
  }
  for(int j=0;j<n;j++)D[k][j]=vp(D[k][j],newhub[j]);
  active[k]=active[k]||active[l]||active[m];
 }
 vector<vector<Edge>> E;vector<End> T;
 for(int l=0;l<=L;l++){
  E.emplace_back();for(int e=0;e<8;e++)E[l].emplace_back(n);T.emplace_back(n);
  for(int e=0;e<8;e++)for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   auto k=kern(l,I(H[e])+u[i]+u[j],sq(r[i])+sq(r[j]),I(2)*r[i]*r[j],e==7?tagd:0,e==7?tage:0);
   V v=vm(D[C[e]][i],wt(C[e],i));auto &z=E[l][e];int p=i*n+j;setj(z.b,p,prod(k.l,v.p));setj(z.a,p,prod(k.l,v.a));setj(z.s,p,prod(k.l,v.s));
   if(e==7){
    End &t=T[l];setj(t.ss,p,prod(k.s,v.p));
    I a=I(2*tagd)*r[i],b=I(2*tagd)*r[j];
    setj(t.dl,p,size(prod(k.d,v.p),a));setj(t.dr,p,size(prod(k.d,v.p),b));
    setj(t.dbl,p,size(prod(k.d,v.a),a));setj(t.dbr,p,size(prod(k.d,v.a),b));
   }
  }
 }
 K Z{},diag{},pair{},cross{},tag{};
 for(int l=0;l<=L;l++){
  array<MK const*,8>P;for(int j=0;j<8;j++)P[j]=&E[l][j].b;
  Z=add(Z,size(trv(P),I(2*l+1)));
  for(int a=0;a<8;a++)if(active[C[a]]){auto A=P;A[a]=&E[l][a].s;diag=add(diag,size(trv(A),I(2*l+1)));}
  auto A=P;if(tagd||tage){ A[7]=&T[l].ss;tag=add(tag,size(trv(A),I(2*l+1)));}
  if(tagd&&active[C[7]]){A=P;A[7]=&T[l].dbl;cross=add(cross,size(trv(A),I(2*(2*l+1))/I(3)));}
  if(tagd&&active[C[0]]){A=P;A[0]=&E[l][0].a;A[7]=&T[l].dr;cross=add(cross,size(trv(A),I(2*(2*l+1))/I(3)));}
 }
 for(int l=0;l<L;l++){
  for(int a=0;a<8;a++)if(active[C[a]]){
   for(int b=a+1;b<8;b++)if(active[C[b]])for(int d=0;d<=1;d++){
    array<MK const*,8>P;for(int e=0;e<8;e++){int j=l+(a<=e&&e<b?d:1-d);P[e]=e==a||e==b?&E[j][e].a:&E[j][e].b;}
    pair=add(pair,size(trv(P),I(2*(l+1))/I(3)));
   }
   for(int b:{0,7})if(tagd&&a!=b)for(int d=0;d<=1;d++){
    array<MK const*,8>P;int aa=min(a,b),bb=max(a,b);
    for(int e=0;e<8;e++){int j=l+(aa<=e&&e<bb?d:1-d);
     P[e]=e==7?(a==7?&T[j].dbr:(b==7?&T[j].dl:&T[j].dr)):(e==a?&E[j][e].a:&E[j][e].b);
    }
    cross=add(cross,size(trv(P),I(2*(l+1))/I(3)));
   }
  }
 }
 // Important case a=7 and right edge source: T.dbr includes local A.
 cout<<setprecision(22);
 for(auto q:{Z,diag,pair,tag,cross})cout<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b<<"\n";
 cerr<<"shift="<<offset<<" active_core=";for(int c:C)cerr<<active[c];cerr<<endl;
}
