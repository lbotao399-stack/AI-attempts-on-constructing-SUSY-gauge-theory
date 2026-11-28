#include <sstream>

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
I gaunt(int l,int j,int d){
 int s=l+j+d,g=s/2;if(s%2||max(l,max(j,d))>g)return I(0);
 I f[24];f[0]=I(1);for(int i=1;i<24;i++)f[i]=f[i-1]*I(i);
 I x=f[g]/(f[g-l]*f[g-j]*f[g-d]);
 return sq(x)*f[2*(g-l)]*f[2*(g-j)]*f[2*(g-d)]/f[2*g+1];
}
#ifdef DIRECT_PERP
constexpr int CASES=1;
#else
constexpr int CASES=7;
#endif
int main(int argc,char **argv){
 assert(argc==5);ifstream f(argv[1]),g(argv[2]),C(argv[3]);bool legacy=atoi(argv[4]);
 int n,m,d,e;f>>n>>d>>e;g>>m;assert(n>=125&&m==41);
 for(int j=0;j<=24;j++)c[j]=j?c[j-1]/I(4*j*(j+1)):I(1);
 vector<NN> a(n);vector<vector<K>> cut(2,vector<K>(n*n));
 if(!legacy){
  string row;int l,i,j;char t;X q1,q2,q3,q4;int count[2]{};
  for(int z=0;z<2*n*n;z++){
   getline(C,row);stringstream s(row);string label;getline(s,label,',');if(label=="witness"){z--;continue;}assert(label=="bank");
   s>>l>>t>>i>>t>>j>>t>>q1>>t>>q2>>t>>q3>>t>>q4;assert(!s.fail()&&i==count[l]/n&&j==count[l]%n);
   cut[l][i*n+j]={I(down(q1),up(q2)),I(down(q3),up(q4))};count[l]++;
  }
  assert(count[0]==n*n&&count[1]==n*n);
 }else for(auto &q:cut[0])q={I(1),I(0)};
 for(auto &q:a){
  q.u=read(f);q.w=read(f);q.r=root(I(1)-sq(q.u));
  K f7=scaleF(7,q.u),f3=scaleF(3,q.u), E4=rawexp(I(4)*q.u);
  q.wv=size(prod(E4,fpow(f7,legacy?3:2)),q.w);
  q.wx=size(prod(prod(E4,f3),f7),q.w);
  q.wy=size(prod(rawexp(I(5)*q.u),fpow(f7,legacy?2:1)),q.w);
  q.wz=size(prod(prod(rawexp(I(2)*q.u),f3),fpow(f7,3)),q.w);
  q.we=size(rawexp(I(5)*q.u),q.w);
 }
 vector<I> T(m),W(m);vector<array<I,LC+1>> P(m);
 for(int j=0;j<m;j++){T[j]=read(g);W[j]=read(g);P[j]=LP(T[j]);}
 I u1=I(3)/I(5),u2=I(-3)/I(5),r1=I(4)/I(5),n1(1);
 vector<Modal> Left(n),Right(n);
 vector<array<S,2>> LV(n);
 vector<array<K,4>> em[7],xm[7];
 for(int rev=0;rev<CASES;rev++){em[rev].resize(n);xm[rev].resize(n);}
 for(int i=0;i<n;i++)for(int j=0;j<m;j++){
  auto q=a[i];I t=T[j];
  for(int h=0;h<2;h++){
   I u=h?u2:u1;
   I G=I(38)+I(12)*(u+q.u)+I(2)*(u*q.u+r1*q.r*t);
   auto F0=F(G);K y=prod({F0[0],F0[1]},q.wz);
   for(int l=0;l<=LC;l++){
    K &t0=h?Right[i][l]:Left[i][l];
    t0=add(t0,size(y,P[j][l]*W[j]));
   }
  }
  for(int l=0;l<2;l++)LV[i][l]=sum(LV[i][l],scal(therm(armJet(u1,r1,q,t,n1),q.wv),W[j]*P[j][l]));
 }
 for(int i=0;i<n;i++){
  auto h=a[i];Modal A{},B{};
  for(int j=0;j<n;j++){
   auto q=primitive(h.u,a[j].u,h.r,a[j].r);
   for(int l=0;l<=LC;l++){A[l]=add(A[l],prod(q[l],Left[j][l]));B[l]=add(B[l],prod(q[l],Right[j][l]));}
  }
#ifdef DIRECT_PERP
  I c4=root(I(1)/I(2)), c8=root((I(1)+c4)/I(2)), c38=root((I(1)-c4)/I(2));
  I qphi[4]={root((I(1)+c8)/I(2)),root((I(1)+c38)/I(2)),root((I(1)-c38)/I(2)),root((I(1)-c8)/I(2))};
  for(int it=0;it<m;it++){
   K aa{},bb{};
   for(int l=0;l<=LC;l++)aa=add(aa,size(A[l],I(2*l+1)*P[it][l]));
   I rad=root(I(1)-sq(T[it]));
   for(I c:qphi)for(int sg:{1,-1}){
    auto Qp=LP(I(sg)*rad*c);
    for(int l=0;l<=LC;l++)bb=add(bb,size(B[l],I(2*l+1)*Qp[l]/I(8)));
   }
   for(int d=0;d<=3;d++){
    K ab=size(prod(prod(aa,bb),h.we),W[it]*P[it][d]*I(2*d+1));
    em[0][i][d]=add(em[0][i][d],ab);
   }
  }
#else
  for(int rev=0;rev<CASES;rev++)for(int d=0;d<=3;d++){
   K E{};for(int l=0;l<=LC;l++)for(int j=max(0,l-d);j<=min(LC,l+d);j++){
    if((l+j+d)%2||l+j<d||j!=rev)continue;
    I w=I((2*l+1)*(2*j+1))*gaunt(l,j,d);
    E=add(E,size(prod(A[l],B[j]),w));
   }
   em[rev][i][d]=size(prod(E,h.we),I(2*d+1));
  }
#endif
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  auto q=primitive(a[i].u,a[j].u,a[i].r,a[j].r);
  for(int rev=0;rev<CASES;rev++)for(int l=0;l<=3;l++)xm[rev][i][l]=add(xm[rev][i][l],prod(q[l],em[rev][j][l]));
 }
 I Tm[6][6]{},Tm2[6][6]{};
 for(int j=0;j<6;j++){
  if(j+1<6)Tm[j+1][j]=I(j+1)/I(2*j+1);
  if(j)Tm[j-1][j]=I(j)/I(2*j+1);
 }
 for(int l=0;l<6;l++)for(int j=0;j<6;j++)for(int p=0;p<6;p++)Tm2[l][j]=Tm2[l][j]+Tm[l][p]*Tm[p][j];
 vector<array<S,2>> RM[7];for(int rev=0;rev<CASES;rev++)RM[rev].resize(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  auto x=a[i],y=a[j]; K G[4][3]{};
  I gss=I(2)-I(2)*(I(6)+x.u+y.u);
  for(int p=0;p<m;p++){
   I Fg=I(38)+I(12)*(x.u+y.u)+I(2)*(x.u*y.u+x.r*y.r*T[p]);
   auto q=F(Fg);
   for(int l=0;l<4;l++)for(int h=0;h<3;h++)G[l][h]=add(G[l][h],size({q[2*h],q[2*h+1]},P[p][l]*W[p]));
  }
  for(int o=0;o<2;o++)for(int k=0;k<4;k++){
   if(abs(o-k)>2)continue;
   S J{};
   if(o==k){J.z=G[o][0];J.b=size(G[o][1],gss);}
   if(abs(o-k)==1)
    J.a=size(add(size(G[o][1],x.r),size(G[k][1],y.r)),I(-2)*Tm[o][k]);
   if((o+k)%2==0){
    K h=add(size(G[o][2],sq(x.r)*Tm2[o][k]),size(G[k][2],sq(y.r)*Tm2[o][k]));
    for(int l=max(0,o-1);l<=o+1;l++)if(abs(l-k)==1&&abs(l-o)==1)
     h=add(h,size(G[l][2],I(2)*x.r*y.r*Tm[o][l]*Tm[l][k]));
    J.b=add(J.b,size(h,I(4)));
   }
   for(int rev=0;rev<CASES;rev++)RM[rev][j][o]=sum(RM[rev][j][o],therm(J,prod(x.wx,xm[rev][i][k])));
  }
 }
 S Z[7]{};
 for(int rev=0;rev<CASES;rev++)for(int l=0;l<2;l++)for(int i=0;i<n;i++){
  S h{};for(int j=0;j<n;j++)h=sum(h,therm(RM[rev][j][l],prod(a[j].wy,cut[l][i*n+j])));
  Z[rev]=sum(Z[rev],mult(h,LV[i][l]));
 }
 K f1=prod(rawexp(I(3)*u1),scaleF(7,u1));
 K f2=prod(prod(rawexp(I(3)*u2),scaleF(3,u2)),fpow(scaleF(7,u2),2));
 K f3=prod(rawexp(I(3)*u1),fpow(scaleF(7,u1),4));
 K f4=prod(rawexp(I(3)*u2),fpow(scaleF(7,u2),4));
 K Bp=prod(prod(f1,f2),prod(f3,f4));
 S unary=source(I(10)+I(6)*u1,I(6)*r1,I(-6)*u1,I(36)*sq(r1));
 cout<<setprecision(22);
#ifdef DIRECT_PERP
 emit("perpendicular",n1,therm(mult(Z[0],unary),Bp));
#else
 for(int rev=0;rev<CASES;rev++)emit(("coefficient"+to_string(rev)).c_str(),n1,therm(mult(Z[rev],unary),Bp));
#endif
}
