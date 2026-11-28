#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
struct S {K z,a,b;};
S sum(S a,S b){return{add(a.z,b.z),add(a.a,b.a),add(a.b,b.b)};}
S scal(S a,I w){return{size(a.z,w),size(a.a,w),size(a.b,w)};}
S mult(S a,S b){return {prod(a.z,b.z),add(prod(a.a,b.z),prod(a.z,b.a)),
add(add(prod(a.b,b.z),prod(a.z,b.b)),size(prod(a.a,b.a),I(2)))};}
S source(I g,I gs,I gss,I square_gs){auto v=F(g);return {{v[0],v[1]},size({v[2],v[3]},gs),add(size({v[2],v[3]},gss),size({v[4],v[5]},square_gs))};}
K rawexp(I x){ // exact degree48 in x and its thermal derivative
 K p{};I a(1);
 for(int i=0;i<=48;i++){p=add(p,{a,I(i)*a});a=(a*x)/I(i+1);}
 return p;
}
K scaleF(int h,I u){auto q=F(I(h*h+1)+I(2*h)*u);return{q[0],q[1]};}
K fpow(K a,int n){K p{I(1),I(0)};for(int j=0;j<n;j++)p=prod(p,a);return p;}
S therm(S a,K b){return mult(a,{b,{},{}});}
struct NodeD {I u,r,w;K w1,wx,wy;};
void emit(char const *name,I pn,S J) {
 auto box=[&](I x){cout<<','<<x.a<<','<<x.b;};
 cout<<name;box(pn);
 for(auto q:{J.z,J.a,J.b}){box(q.a);box(q.b);}
 cout<<'\n';
}
constexpr int LC=6;
using Modal=array<K,LC+1>;
struct NN{I u,r,w;K wv,wx,wy,wz,we;};
array<I,LC+1> LP(I t){
 array<I,LC+1> a{};a[0]=I(1);a[1]=t;
 for(int l=1;l<LC;l++)a[l+1]=(I(2*l+1)*t*a[l]-I(l)*a[l-1])/I(l+1);
 return a;
}
Modal primitive(I u,I v,I r,I s) {
 I x=u*v, y=r*s, a(1);K E{};
 for(int n=0;n<=24;n++){E=add(E,{a,I(n)*a});a=a*x/I(n+1);}
 I r2=sq(y), b(1);Modal R{};
 for(int l=0;l<=LC;l++){
  K A{};I z=b;
  for(int m=0;m<=12;m++){
   A=add(A,{z,I(l+2*m)*z});
   z=z*r2/I((2*m+2)*(2*l+2*m+3));
  }
  R[l]=prod(E,A);
  b=b*y/I(2*l+3);
 }
 return R;
}
S armJet(I u,I r,NN y,I t,I mu){
 I v=I(6)+u, dot=r*y.r*t;
 I g=sq(v)+I(2)*v*y.u+I(1)+sq(r)+I(2)*dot;
 I z=r+y.r*t;
 I gs=I(-2)*mu*z,gss=I(2)-I(2)*(v+y.u);
 I gs2=I(4)*(sq(mu)*sq(z)+(I(1)-sq(mu))*sq(y.r)*(I(1)-sq(t))/I(2));
 return source(g,gs,gss,gs2);
}
int main(int argc,char **argv){
 assert(argc==3);ifstream f(argv[1]),g(argv[2]);int n,m,d,e;f>>n>>d>>e;g>>m;assert(n>=125&&m==41);
 for(int j=0;j<=24;j++)c[j]= j? c[j-1]/I(4*j*(j+1)):I(1);
 vector<NN> a(n);
 for(auto &q:a){
  q.u=read(f);q.w=read(f);q.r=root(I(1)-sq(q.u));
  K f7=scaleF(7,q.u),f3=scaleF(3,q.u), E4=rawexp(I(4)*q.u); 
  q.wv=size(prod(E4,fpow(f7,3)),q.w);
  q.wx=size(prod(prod(E4,f3),f7),q.w);
  q.wy=size(prod(rawexp(I(5)*q.u),fpow(f7,2)),q.w);
  q.wz=size(prod(prod(rawexp(I(2)*q.u),f3),fpow(f7,3)),q.w);
  q.we=size(rawexp(I(5)*q.u),q.w);
 }
 vector<I> T(m),W(m);vector<array<I,LC+1>> P(m);
 for(int j=0;j<m;j++){T[j]=read(g);W[j]=read(g);P[j]=LP(T[j]);}
 I u1=I(3)/I(5),u2=I(-3)/I(5),r1=I(4)/I(5);
 vector<Modal> Left(n),Right(n);
 vector<array<K,4>> MX(n);
 S oldArm[4]{};
 I mu[]={I(-1),I(0),I(1)/I(2),I(1)};
 for(int i=0;i<n;i++)for(int j=0;j<m;j++){
  auto q=a[i];I t=T[j];
  for(int h=0;h<2;h++){
   I u=h?u2:u1;
   I g=I(38)+I(12)*(u+q.u)+I(2)*(u*q.u+r1*q.r*t);
   auto F0=F(g);K y=prod({F0[0],F0[1]},q.wz);
   for(int l=0;l<=LC;l++){
    K &t0=h?Right[i][l]:Left[i][l];
    t0=add(t0,size(y,P[j][l]*W[j]));
   }
  }
  for(int k=0;k<4;k++) oldArm[k]=sum(oldArm[k],scal(therm(armJet(u1,r1,q,t,mu[k]),q.wv),W[j]));
 }
 for(int i=0;i<n;i++){
  auto x=a[i];S par{},perp{};
  for(auto y:a)for(int j=0;j<m;j++){
   par=sum(par,scal(therm(armJet(x.u,x.r,y,T[j],I(1)),y.wy),W[j]));
   perp=sum(perp,scal(therm(armJet(x.u,x.r,y,T[j],I(0)),y.wy),W[j]));
  }
  MX[i][0]=prod(x.wx,par.z);MX[i][1]=prod(x.wx,par.a);
  MX[i][2]=prod(x.wx,size(add(par.b,size(perp.b,I(2))),I(1)/I(3)));
  MX[i][3]=prod(x.wx,size(add(par.b,size(perp.b,I(-1))),I(2)/I(3)));
 }
 S net[2][4]{};
 for(auto h:a){
  Modal A{},B{};array<K,4>x{};
  for(int i=0;i<n;i++){
   auto q=primitive(h.u,a[i].u,h.r,a[i].r);
   for(int l=0;l<=LC;l++){A[l]=add(A[l],prod(q[l],Left[i][l]));B[l]=add(B[l],prod(q[l],Right[i][l]));}
   for(int l=0;l<4;l++)x[l]=add(x[l],prod(q[(l==2)?0:l==3?2:l],MX[i][l]));
  }
#ifdef DIRECT_GAUNT
  auto gaunt=[](int l,int j,int d){
   int s=l+j+d,g=s/2;if(s%2||max(l,max(j,d))>g)return I(0);
   I f[24];f[0]=I(1);for(int i=1;i<24;i++)f[i]=f[i-1]*I(i);
   I x=f[g]/(f[g-l]*f[g-j]*f[g-d]);
   return sq(x)*f[2*(g-l)]*f[2*(g-j)]*f[2*(g-d)]/f[2*g+1];
  };
  for(int rev=0;rev<2;rev++){
   K C[3]{};
   for(int d=0;d<=2;d++)for(int l=0;l<=LC;l++)for(int j=max(0,l-d);j<=min(LC,l+d);j++){
    if((l+j+d)%2||l+j<d)continue;
    I w=I((rev&&(j%2))?-1:1)*I((2*l+1)*(2*j+1))*gaunt(l,j,d);
    C[d]=add(C[d],size(prod(A[l],B[j]),w));
   }
   for(int k=0;k<4;k++){
    I p2=(I(3)*sq(mu[k])-I(1))/I(2);
    S q{prod(x[0],C[0]),size(prod(x[1],C[1]),mu[k]),add(prod(x[2],C[0]),size(prod(x[3],C[2]),p2))};
    net[rev][k]=sum(net[rev][k],therm(q,h.we));
   }
  }
#else
  for(int j=0;j<m;j++)for(int rev=0;rev<2;rev++){
   K aa{},bb{};
   for(int l=0;l<=LC;l++){
    aa=add(aa,size(A[l],I(2*l+1)*P[j][l]));
    bb=add(bb,size(B[l],I((rev&&(l%2))?-(2*l+1):(2*l+1))*P[j][l]));
   }
   K w=size(prod(prod(aa,bb),h.we),W[j]);
   for(int k=0;k<4;k++){
    I m2=(I(3)*sq(mu[k])-I(1))/I(2);
    S q{x[0],size(x[1],P[j][1]*mu[k]),add(x[2],size(x[3],P[j][2]*m2))};
    net[rev][k]=sum(net[rev][k],therm(q,w));
   }
  }
#endif
 }
 K f1=prod(rawexp(I(3)*u1),scaleF(7,u1));
 K f2=prod(prod(rawexp(I(3)*u2),scaleF(3,u2)),fpow(scaleF(7,u2),2));
 K f3=prod(rawexp(I(3)*u1),fpow(scaleF(7,u1),4));
 K f4=prod(rawexp(I(3)*u2),fpow(scaleF(7,u2),4));
 K Bp=prod(prod(f1,f2),prod(f3,f4));
 cout<<setprecision(22);
 for(int rev=0;rev<2;rev++)for(int k=0;k<4;k++){
  I pn=mu[k]*r1;
  S pUnary=source(I(10)+I(6)*u1,I(6)*pn,I(-6)*u1,I(36)*sq(pn));
  emit(rev?"network_reverse":"network_parallel",mu[k],net[rev][k]);
  emit(rev?"patch_reverse":"patch_parallel",mu[k],therm(mult(mult(net[rev][k],pUnary),oldArm[k]),Bp));
 }
}
