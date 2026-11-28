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
#include "ifleft74-tilt-tensor/continuum.inc"
constexpr int QD=4, BC=13;
struct ANode {I x,y,z,w;array<I,NH> Y;array<I,LC+1> P,B;};
S fromF(array<I,6> const&F0,I gs,I gss) {
 return {{F0[0],F0[1]},size({F0[2],F0[3]},gs),add(size({F0[2],F0[3]},gss),size({F0[4],F0[5]},sq(gs)))};
}
constexpr int RD=48;
using LB=array<K,RD+1>;
using JT=array<S,QD>;
using HM=array<JT,NH>;
using TB=array<array<JT,LC+1>,BC>;
vector<K> mul2(vector<K> const&a,array<I,3> const&b){
 int n=a.size()-1;vector<K> out(n+3);
 I den((n+1)*(n+2));
 for(int i=0;i<=n;i++){
  out[i]=add(out[i],size(a[i],b[0]*I((n+2-i)*(n+1-i))/den));
  out[i+1]=add(out[i+1],size(a[i],b[1]*I(2*(i+1)*(n+1-i))/den));
  out[i+2]=add(out[i+2],size(a[i],b[2]*I((i+1)*(i+2))/den));
 }
 return out;
}
LB Fparam(I w,I r,I tau){
 I a=I(1)/I(3),b=I(2)/I(3),p=I(38)+I(12)*w, q=I(12)+I(2)*w;
 I g0=p-q,g1=I(4)*r*tau,g2=p+q;
 array<I,3>D{I(1)+sq(a),I(1)+a*b,I(1)+sq(b)};
 array<I,3>G{g0+g1*a+g2*sq(a),g0+g1*(a+b)/I(2)+g2*a*b,g0+g1*b+g2*sq(b)};
 assert(G[0].a>0&&G[1].a>0&&G[2].a>0);
 vector<K> s{{c[24],I(48)*c[24]}},d{{I(1),I(0)}};
 for(int j=23;j>=0;j--){
  s=mul2(s,G);d=mul2(d,D);
  for(int i=0;i<(int)s.size();i++)s[i]=add(s[i],prod(d[i],{c[j],I(2*j)*c[j]}));
 }
 LB out;copy(s.begin(),s.end(),out.begin());
 return out;
}
int main(int argc,char **argv){
 assert(argc==6); int ur=atoi(argv[5]);assert(ur==-1||ur==0);ifstream f(argv[1]),g(argv[2]),C(argv[3]);int kcase=atoi(argv[4]);assert(0<=kcase&&kcase<=1);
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
 I u1=I(3*ur)/I(5),u3=I(3)/I(5),u4=I(-3)/I(5),r1=(ur?I(4)/I(5):I(1));
 I t2=root(I(1)/I(2));I NS[QD][3]={{I(0),I(0),I(1)},{I(1),I(0),I(0)},{I(0),I(1),I(0)},{t2,I(0),t2}};
 vector<array<ANode,32>> ang(m);
 I c4=t2,c8=root((I(1)+c4)/I(2)),c16=root((I(1)+c8)/I(2)),s16=root((I(1)-c8)/I(2));
 for(int h=0;h<m;h++){
  I rr=root(I(1)-sq(T[h])),x(1),y(0);
  for(int j=0;j<32;j++){
   I xx=x*rr,yy=y*rr,z=T[h];ang[h][j]={xx,yy,z,W[h]/I(32),harmonics(xx,yy,z),P[h],{}};
   I nx=c16*x-s16*y;y=s16*x+c16*y;x=nx;
  }
 }
 I TT[3][NH][NH]{},TM[QD][NH][NH]{},TM2[QD][NH][NH]{};
 tmat(TT);
 for(int q=0;q<QD;q++)for(int o=0;o<NH;o++)for(int i=0;i<NH;i++)
  for(int ax=0;ax<3;ax++)TM[q][o][i]=TM[q][o][i]+NS[q][ax]*TT[ax][o][i];
 for(int q=0;q<QD;q++)for(int o=0;o<NH;o++)for(int i=0;i<NH;i++)for(int b=0;b<NH;b++)
  TM2[q][o][i]=TM2[q][o][i]+TM[q][o][b]*TM[q][b][i];
 vector<Modal> Left(n);
 vector<array<JT,4>> LV(n),YM(n);
 for(int i=0;i<n;i++)for(int j=0;j<m;j++){
  auto q=a[i];I t=T[j];
  I base=I(38)+I(12)*(u1+q.u)+I(2)*(u1*q.u+r1*q.r*t);
  auto F0=F(base);I gss=I(2)-I(2)*(I(6)+u1+q.u);
  K y=prod({F0[0],F0[1]},q.wz);
  for(int l=0;l<=LC;l++)Left[i][l]=add(Left[i][l],size(y,P[j][l]*W[j]));
  for(auto p:ang[j])for(int w=0;w<QD;w++){
   I gs=I(-2)*(r1*NS[w][2]+q.r*(NS[w][0]*p.x+NS[w][1]*p.y+NS[w][2]*p.z));
   S R=therm(fromF(F0,gs,gss),q.wv);
   for(int l=0;l<4;l++)LV[i][l][w]=sum(LV[i][l][w],scal(R,p.Y[l]*p.w));
  }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int l=0;l<4;l++)for(int q=0;q<QD;q++)
  YM[j][l][q]=sum(YM[j][l][q],therm(LV[i][l][q],prod(a[j].wy,cut[LL[l]][i*n+j])));
 vector<HM> XM(n),EM(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  auto x=a[i],y=a[j];K G[4][3]{};I gss=I(2)-I(2)*(I(6)+x.u+y.u);
  for(int p=0;p<m;p++){
   I Fg=I(38)+I(12)*(x.u+y.u)+I(2)*(x.u*y.u+x.r*y.r*T[p]);auto q=F(Fg);
   for(int l=0;l<4;l++)for(int h=0;h<3;h++)G[l][h]=add(G[l][h],size({q[2*h],q[2*h+1]},P[p][l]*W[p]));
  }
  for(int o=0;o<4;o++)for(int k=0;k<NH;k++){
   int lo=LL[o],li=LL[k];if(abs(lo-li)>2)continue;
   for(int q=0;q<QD;q++){
    S J{};
    if(o==k){J.z=G[lo][0];J.b=size(G[lo][1],gss);}
    if(abs(lo-li)==1)J.a=size(add(size(G[lo][1],x.r),size(G[li][1],y.r)),I(-2)*TM[q][o][k]);
    if((lo+li)%2==0){
     K h=add(size(G[lo][2],sq(x.r)*TM2[q][o][k]),size(G[li][2],sq(y.r)*TM2[q][o][k]));
     for(int l=0;l<NH;l++)if(abs(LL[l]-li)==1&&abs(LL[l]-lo)==1)
      h=add(h,size(G[LL[l]][2],I(2)*x.r*y.r*TM[q][o][l]*TM[q][l][k]));
     J.b=add(J.b,size(h,I(4)));
    }
    XM[i][k][q]=sum(XM[i][k][q],mult(J,YM[j][o][q]));
   }
  }
 }
 vector<vector<Modal>> Pmat(n,vector<Modal>(n));
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
  auto p=primitive(a[i].u,a[j].u,a[i].r,a[j].r);Pmat[i][j]=Pmat[j][i]=p;
 }
 vector<TB> Dual(n);
 auto GWq=Gweights();
 for(int i=0;i<n;i++){
  Modal A{};
  for(int j=0;j<n;j++){
   auto p=Pmat[i][j];K wx=a[j].wx;
   for(int l=0;l<=LC;l++)A[l]=add(A[l],prod(p[l],Left[j][l]));
   K ww=prod(wx,a[i].we);
   for(int l=0;l<NH;l++)for(int q=0;q<QD;q++)EM[i][l][q]=sum(EM[i][l][q],therm(XM[j][l][q],prod(p[LL[l]],ww)));
  }
  for(auto w:GWq){
   I sign=(kcase&&w.par)?I(-1):I(1);
   K z=size(A[w.l],sign*w.w);
   for(int q=0;q<QD;q++)Dual[i][w.d][w.j][q]=sum(Dual[i][w.d][w.j][q],therm(EM[i][w.h][q],z));
  }
 }
 vector<TB> proj(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  auto p=Pmat[i][j];
  for(int l=0;l<=LC;l++){
   K ww=prod(p[l],a[i].wz);
   for(int d=0;d<BC;d++)for(int q=0;q<QD;q++)proj[i][d][l][q]=sum(proj[i][d][l][q],therm(Dual[j][d][l][q],ww));
  }
 }
 array<array<JT,BC>,RD+1> Z{};
 for(int i=0;i<n;i++){
  auto h=a[i];array<LB,LC+1>B{};
  for(int j=0;j<m;j++){
   auto r=Fparam(h.u,h.r,T[j]);
   for(int l=0;l<=LC;l++){I p=W[j]*P[j][l];for(int k=0;k<=RD;k++)B[l][k]=add(B[l][k],size(r[k],p));}
  }
  for(int k=0;k<=RD;k++)for(int d=0;d<BC;d++)for(int q=0;q<QD;q++)for(int l=0;l<=LC;l++)
   Z[k][d][q]=sum(Z[k][d][q],therm(proj[i][d][l][q],B[l][k]));
 }
 K f1=prod(rawexp(I(3)*u1),scaleF(7,u1)),f3=prod(rawexp(I(3)*u3),fpow(scaleF(7,u3),4)),f4=prod(rawexp(I(3)*u4),fpow(scaleF(7,u4),4));
 K Bp=prod(prod(f1,f3),f4);
 char const *labels[]={"z","x","y","diag"};cout<<setprecision(22);
 for(int a=0;a<=RD;a++)for(int b=0;b<BC;b++)for(int q=0;q<QD;q++){
  I p=r1*NS[q][2];S unary=source(I(10)+I(6)*u1,I(6)*p,I(-6)*u1,I(36)*sq(p));
  emit((to_string(a)+"-"+to_string(b)+"-"+labels[q]).c_str(),I(kcase),therm(mult(Z[a][b][q],unary),Bp));
 }
}
