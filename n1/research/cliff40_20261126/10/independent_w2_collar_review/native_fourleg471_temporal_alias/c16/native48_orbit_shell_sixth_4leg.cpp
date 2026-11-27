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
struct Vertex{int par,leg,h,mask=0;vector<int> kids;vector<Loc> local;map<int,vector<Y>> cache;};
int main(int argc,char **argv){
 ifstream f(argv[1]);int n,S;f>>n>>S;int L=atoi(argv[2]);assert(L>=1&&L<=9&&S==44);
 vector<I> u(n),r(n),w(n);for(int i=0;i<n;i++){u[i]=read(f);w[i]=read(f);r[i]=root(I(1)-sq(u[i]));}
 c[0]=I(1);for(int j=1;j<=24;j++)c[j]=c[j-1]/I(4*j*(j+1));vector<Vertex> V(S);
 int offset=0,edgecount=0;bool need2=false;
 for(int j=0;j<S;j++){
  Vertex &x=V[j];f>>x.par>>x.leg>>x.h;
  if(x.par>=0){assert(x.par>j);V[x.par].kids.push_back(j);edgecount++;need2|=x.h==2;}
  if(x.leg>=0){if(x.leg)x.mask=3<<(2*x.leg);continue;}
  int h,d,e,t;f>>h>>d>>e>>t;offset+=h;
  vector<array<int,4>> A(t);for(auto& p:A)for(int& h:p)f>>h;
  for(int i=0;i<n;i++){
   Loc z=ex(h,d,e,u[i],r[i]);for(auto p:A)z=pro(z,fx(p[0],p[1],p[2],p[3],u[i],r[i]));x.local.push_back(z);
  }
  for(int k:x.kids)x.mask|=V[k].mask;
  assert(x.kids.size()==1 || x.kids.size()==2);
 }
 assert(edgecount==43&&V.back().leg==0&&V.back().kids.size()==1);
 vector<vector<vector<K>>> E(7),B0(7),B1(7);
 for(int h:{2,6})if(h==6||need2){
  E[h].assign(L+1,vector<K>(n*n));B0[h].assign(L+1,vector<K>(n));B1[h].assign(L+1,vector<K>(n));
  for(int l=0;l<=L;l++)for(int i=0;i<n;i++){
   B0[h][l][i]=kern(h,l,I(3)/I(5),u[i],I(4)/I(5),r[i]);B1[h][l][i]=kern(h,l,I(-3)/I(5),u[i],I(4)/I(5),r[i]);
   for(int j=0;j<=i;j++){
    K a=kern(h,l,u[i],u[j],r[i],r[j]);E[h][l][i*n+j]=size(a,w[j]);E[h][l][j*n+i]=size(a,w[i]);
   }
  }
 }
 I fac[51];fac[0]=I(1);for(int j=1;j<=50;j++)fac[j]=fac[j-1]*I(j);
 vector<array<int,3>> gp;vector<I> gw;
 for(int l=0;l<=L;l++)for(int m=0;m<=L;m++)for(int z=abs(l-m);z<=min(L+2,l+m);z+=2){
  int g=(l+m+z)/2;I a=fac[g]/(fac[g-l]*fac[g-m]*fac[g-z]);
  I v=I(2*z+1)*sq(a)*fac[2*(g-l)]*fac[2*(g-m)]*fac[2*(g-z)]/fac[2*g+1];gp.push_back({l,m,z});gw.push_back(v);
 }
 auto shift=[&](int l,int dl){return I(dl==1?l+1:l)/I(2*l+1);};
 function<vector<Y> const&(int,int)> eval=[&](int v,int key)->vector<Y> const&{
  auto &x=V[v];key&=x.mask;auto it=x.cache.find(key);if(it!=x.cache.end())return it->second;
  auto &dst=x.cache[key];int h=x.h;dst.resize((L+1)*n);
  if(x.leg>=0){
   int t=key>>(2*x.leg)&3;assert(t<=2);
   for(int l=0;l<=L;l++)for(int i=0;i<n;i++)
    dst[l*n+i].z=size((t==2?B1:B0)[h][l][i],I((t==1&&l%2?-1:1)*(2*l+1)));
   return dst;
  }
  auto const&A=eval(x.kids[0],key);vector<Y> J((L+3)*n);
  if(x.kids.size()==1)copy(A.begin(),A.end(),J.begin());
  else {
   auto const&B=eval(x.kids[1],key);
   for(int g=0;g<(int)gp.size();g++){auto [l,m,z]=gp[g];for(int i=0;i<n;i++)J[z*n+i]=ya(J[z*n+i],ym(yp(A[l*n+i],B[m*n+i]),gw[g]));}
  }
  vector<Y> Q((L+1)*n);
  for(int l=0;l<=L+2;l++)for(int i=0;i<n;i++){
   auto a=J[l*n+i];auto z=x.local[i];int t=l*n+i;
   if(l<=L){Q[t]=ya(Q[t],yf(a,z.z));Q[t].ss=add(Q[t].ss,prod(a.z,z.q));}
   Y lin{{},prod(a.z,z.a),size(prod(a.s,z.a),I(2))};K quad=prod(a.z,z.t);
   for(int dl:{-1,1}){
    int m=l+dl;if(m<0)continue;I b=shift(l,dl);
    if(m<=L)Q[m*n+i]=ya(Q[m*n+i],ym(lin,b));
    for(int dd:{-1,1}){int f=m+dd;if(f>=0&&f<=L)Q[f*n+i].ss=add(Q[f*n+i].ss,size(quad,b*shift(m,dd)));}
   }
  }
  if(x.par==S-1){dst.swap(Q);return dst;}
  for(int l=0;l<=L;l++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
   dst[l*n+i]=ya(dst[l*n+i],yf(Q[l*n+j],E[h][l][i*n+j]));
  return dst;
 };
 cout<<setprecision(22);int root=V.back().kids[0], h=V[root].h;
 for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){
  auto const&Q=eval(root,(b<<2)|(c<<4)|(d<<6));
  for(int a=0;a<3;a++){
   Y v{};for(int l=0;l<=L;l++)for(int i=0;i<n;i++){
    I t=(a==1&&l%2?-1:1);v=ya(v,yf(Q[l*n+i],size((a==2?B1:B0)[h][l][i],t*w[i])));
   }
   cout<<a<<","<<b<<","<<c<<","<<d;
   for(auto z:{v.z,v.s,v.ss})cout<<","<<z.a.a<<","<<z.a.b<<","<<z.b.a<<","<<z.b.b;cout<<"\n";
  }
 }
 int caches=0;for(auto &x:V)caches+=x.cache.size();
 cerr<<"shift="<<offset<<" cached_subtrees="<<caches<<" state="<<n*(L+1)<<endl;
}
