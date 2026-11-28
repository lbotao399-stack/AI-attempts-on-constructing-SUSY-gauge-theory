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

#include "ifleft74-tilt-tensor/coeff.inc"
constexpr int QD=4;
struct ANode {I x,y,z,w;array<I,NH> Y;array<I,LC+1> P,B;};
S fromF(array<I,6> const&F0,I gs,I gss) {
 return {{F0[0],F0[1]},size({F0[2],F0[3]},gs),add(size({F0[2],F0[3]},gss),size({F0[4],F0[5]},sq(gs)))};
}
int main(int argc,char **argv){
 assert(argc==6); int sign=atoi(argv[5]);assert(abs(sign)==1);ifstream f(argv[1]),g(argv[2]),C(argv[3]);int kcase=atoi(argv[4]);assert(0<=kcase&&kcase<=2);
 int n,m,d,e;f>>n>>d>>e;g>>m;assert(n>=125&&m==41);
 for(int j=0;j<=24;j++)c[j]=j?c[j-1]/I(4*j*(j+1)):I(1);
 vector<NN> a(n);vector<vector<K>> cut(2,vector<K>(n*n));
 string row;int l,i,j;char t;X q1,q2,q3,q4;int count[2]{};
 for(int z=0;z<2*n*n;z++){
   getline(C,row);stringstream s(row);string label;getline(s,label,',');if(label=="witness"){z--;continue;}assert(label=="bank");
   s>>l>>t>>i>>t>>j>>t>>q1>>t>>q2>>t>>q3>>t>>q4;assert(!s.fail()&&i==count[l]/n&&j==count[l]%n);
   cut[l][i*n+j]={I(down(q1),up(q2)),I(down(q3),up(q4))};count[l]++;
 }
 assert(count[0]==n*n&&count[1]==n*n);
 for(auto &q:a){
  q.u=read(f);q.w=read(f);q.r=root(I(1)-sq(q.u));
  K f7=scaleF(7,q.u),f3=scaleF(3,q.u), E4=rawexp(I(4)*q.u);
  q.wv=size(prod(E4,fpow(f7,2)),q.w);q.wx=size(prod(prod(E4,f3),f7),q.w);
  q.wy=size(prod(rawexp(I(5)*q.u),f7),q.w);
  q.wz=size(prod(prod(rawexp(I(2)*q.u),f3),fpow(f7,3)),q.w);
  q.we=size(rawexp(I(5)*q.u),q.w);
 }
 vector<I> T(m),W(m);vector<array<I,LC+1>> P(m);
 for(int j=0;j<m;j++){T[j]=read(g);W[j]=read(g);P[j]=LP(T[j]);}
 I u1=I(3)/I(5),u2=(sign<0?I(-4)/I(5):I(-5)/I(13)),r1=I(4)/I(5);
 I r2=root(I(1)-sq(u2));
 I px=kcase?I(3)/I(5):I(1), pz=kcase?I(kcase==1?4:-4)/I(5):I(0);
 I t2=root(I(1)/I(2));
 I NS[QD][3]={{I(0),I(0),I(1)},{I(1),I(0),I(0)},{I(0),I(1),I(0)},{t2,I(0),t2}};
 vector<array<ANode,32>> ang(m);
 I c4=t2,c8=root((I(1)+c4)/I(2)),c16=root((I(1)+c8)/I(2)),s16=root((I(1)-c8)/I(2));
 for(int h=0;h<m;h++){
  I rr=root(I(1)-sq(T[h])),x(1),y(0);
  for(int j=0;j<32;j++){
   I xx=x*rr,yy=y*rr,z=T[h];
   ang[h][j]={xx,yy,z,W[h]/I(32),harmonics(xx,yy,z),P[h],LP(px*xx+pz*z)};
   I nx=c16*x-s16*y;y=s16*x+c16*y;x=nx;
  }
 }
 I TT[3][NH][NH]{},TM[QD][NH][NH]{},TM2[QD][NH][NH]{};
 tmat(TT);
 for(int q=0;q<QD;q++)for(int o=0;o<NH;o++)for(int i=0;i<NH;i++)
  for(int ax=0;ax<3;ax++)TM[q][o][i]=TM[q][o][i]+NS[q][ax]*TT[ax][o][i];
 for(int q=0;q<QD;q++)for(int o=0;o<NH;o++)for(int i=0;i<NH;i++)for(int a=0;a<NH;a++)
  TM2[q][o][i]=TM2[q][o][i]+TM[q][o][a]*TM[q][a][i];
 vector<Modal> Left(n),Right(n);
 vector<array<array<S,4>,QD>> LV(n),RM(n);
 vector<array<K,NH>> em(n),xm(n);
 for(int i=0;i<n;i++)for(int j=0;j<m;j++){
  auto q=a[i];I t=T[j];
  for(int h=0;h<2;h++){
   I u=h?u2:u1;
   I G=I(38)+I(12)*(u+q.u)+I(2)*(u*q.u+(h?r2:r1)*q.r*t);
   auto F0=F(G);K y=prod({F0[0],F0[1]},q.wz);
   for(int l=0;l<=LC;l++){
    K &t0=h?Right[i][l]:Left[i][l];
    t0=add(t0,size(y,P[j][l]*W[j]));
   }
  }
  I base=I(38)+I(12)*(u1+q.u)+I(2)*(u1*q.u+r1*q.r*t);
  auto F0=F(base);I gss=I(2)-I(2)*(I(6)+u1+q.u);
  for(auto p:ang[j])for(int w=0;w<QD;w++){
   I gs=I(-2)*(r1*NS[w][2]+q.r*(NS[w][0]*p.x+NS[w][1]*p.y+NS[w][2]*p.z));
   S R=therm(fromF(F0,gs,gss),q.wv);
   for(int l=0;l<4;l++)LV[i][w][l]=sum(LV[i][w][l],scal(R,p.Y[l]*p.w));
  }
 }
 for(int i=0;i<n;i++){
  auto h=a[i];Modal A{},B{};
  for(int j=0;j<n;j++){
   auto q=primitive(h.u,a[j].u,h.r,a[j].r);
   for(int l=0;l<=LC;l++){A[l]=add(A[l],prod(q[l],Left[j][l]));B[l]=add(B[l],prod(q[l],Right[j][l]));}
  }
  for(int j=0;j<m;j++)for(auto p:ang[j]){
   K X0{},Y0{};
   for(int l=0;l<=LC;l++){
    X0=add(X0,size(A[l],I(2*l+1)*p.P[l]));
    Y0=add(Y0,size(B[l],I(2*l+1)*p.B[l]));
   }
   K z=prod(prod(X0,Y0),h.we);
   for(int l=0;l<NH;l++)em[i][l]=add(em[i][l],size(z,p.w*p.Y[l]));
  }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  auto q=primitive(a[i].u,a[j].u,a[i].r,a[j].r);
  for(int l=0;l<NH;l++)xm[i][l]=add(xm[i][l],prod(q[LL[l]],em[j][l]));
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  auto x=a[i],y=a[j]; K G[4][3]{};
  I gss=I(2)-I(2)*(I(6)+x.u+y.u);
  for(int p=0;p<m;p++){
   I Fg=I(38)+I(12)*(x.u+y.u)+I(2)*(x.u*y.u+x.r*y.r*T[p]);
   auto q=F(Fg);
   for(int l=0;l<4;l++)for(int h=0;h<3;h++)G[l][h]=add(G[l][h],size({q[2*h],q[2*h+1]},P[p][l]*W[p]));
  }
  for(int o=0;o<4;o++)for(int k=0;k<NH;k++){
   int lo=LL[o],li=LL[k];if(abs(lo-li)>2)continue;
   K wx=prod(x.wx,xm[i][k]);
   for(int q=0;q<QD;q++){
    S J{};
    if(o==k){J.z=G[lo][0];J.b=size(G[lo][1],gss);}
    if(abs(lo-li)==1)
     J.a=size(add(size(G[lo][1],x.r),size(G[li][1],y.r)),I(-2)*TM[q][o][k]);
    if((lo+li)%2==0){
     K h=add(size(G[lo][2],sq(x.r)*TM2[q][o][k]),size(G[li][2],sq(y.r)*TM2[q][o][k]));
     for(int l=0;l<NH;l++)if(abs(LL[l]-li)==1&&abs(LL[l]-lo)==1)
      h=add(h,size(G[LL[l]][2],I(2)*x.r*y.r*TM[q][o][l]*TM[q][l][k]));
     J.b=add(J.b,size(h,I(4)));
    }
    RM[j][q][o]=sum(RM[j][q][o],therm(J,wx));
   }
  }
 }
 S Z[QD]{};
 for(int q=0;q<QD;q++)for(int l=0;l<4;l++)for(int i=0;i<n;i++){
  S h{};for(int j=0;j<n;j++)h=sum(h,therm(RM[j][q][l],prod(a[j].wy,cut[LL[l]][i*n+j])));
  Z[q]=sum(Z[q],mult(h,LV[i][q][l]));
 }
 K f1=prod(rawexp(I(3)*u1),scaleF(7,u1));
 K f2=prod(prod(rawexp(I(3)*u2),scaleF(3,u2)),fpow(scaleF(7,u2),2));
 K f3=prod(rawexp(I(3)*u1),fpow(scaleF(7,u1),4));
 I u4=I(-3)/I(5);K f4=prod(rawexp(I(3)*u4),fpow(scaleF(7,u4),4));
 K Bp=prod(prod(f1,f2),prod(f3,f4));
 char const *labels[]={"z","x","y","diag"};
 cout<<setprecision(22);
 for(int q=0;q<QD;q++){
  I p=r1*NS[q][2];
  S unary=source(I(10)+I(6)*u1,I(6)*p,I(-6)*u1,I(36)*sq(p));
  emit(labels[q],I(kcase),therm(mult(Z[q],unary),Bp));
 }
}
