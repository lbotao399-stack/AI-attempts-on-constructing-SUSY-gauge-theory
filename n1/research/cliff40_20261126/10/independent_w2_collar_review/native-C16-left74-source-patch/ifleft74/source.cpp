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
int main(int argc,char **argv){
 assert(argc==4 || argc==8);
 ifstream f(argv[1]),t(argv[2]);int n,m,irrelevantS,irrelevantC;f>>n>>irrelevantS>>irrelevantC;t>>m;assert(n>=125&&m==41);
 for(int j=0;j<=24;j++){if(j==0)c[j]=I(1);else c[j]=c[j-1]/I(4*j*(j+1));}
 vector<NodeD> a(n);for(auto &x:a) {
 x.u=read(f); x.w=read(f); x.r=root(I(1)-sq(x.u));
 auto U7=scaleF(7,x.u),U3=scaleF(3,x.u);
 x.w1=size(prod(rawexp(I(4)*x.u),fpow(U7,3)),x.w);
 x.wx=size(prod(prod(rawexp(I(4)*x.u),U3),fpow(U7,2)),x.w);
 x.wy=size(prod(rawexp(I(5)*x.u),fpow(U7,2)),x.w);
 }
 vector<I> T(m),W(m);for(int j=0;j<m;j++){T[j]=read(t);W[j]=read(t);}
 S joint{}, arms[3]{};
 auto parse=[](char const *t){X z=stold(t);assert(z>=-1&&z<=1);return I(max((X)-1,down(z)),min((X)1,up(z)));};
 I u=I(3)/I(5),rr=I(4)/I(5),u2(1),u3(1),u4(1);bool pole=false;
 if(argc==8){
  u=parse(argv[3]);u2=parse(argv[5]);u3=parse(argv[6]);u4=parse(argv[7]);
  pole=string(argv[3])=="1"||string(argv[3])=="-1";if(pole){u=I(stold(argv[3]));rr=I(0);}else rr=root(I(1)-sq(u));
 }
 I v=I(6)+u;
 I pp[]={I(-1)*rr,I(0),rr};int cases=3;
 if(argc==8){cases=1;pp[0]=rr*parse(argv[4]);}
 for(auto x:a)for(int j=0;j<m;j++){
  I w=T[j], base=I(2)*x.r*w, g=sq(v)+I(2)*v*x.u+I(1)+sq(rr)+base*rr;
  for(int z=0;z<cases;z++){
    if(pole){
     I gss=I(2)-I(2)*(v+x.u);
     arms[z]=sum(arms[z],scal(therm(source(g,I(0),gss,I(4)*sq(x.r)/I(3)),x.w1),W[j]));
     continue;
    }
    I p=pp[z], rs=I(-1)*p/rr, rss=(I(1)-sq(rs))/rr;
    I gs=I(-2)*p+rs*base;
    I gss=I(2)-I(2)*(v+x.u)+rss*base;
    arms[z]=sum(arms[z],scal(therm(source(g,gs,gss,sq(gs)),x.w1),W[j]));
  }
 }
 for(auto x:a)for(auto y:a)for(int j=0;j<m;j++){
  I dot=x.u*y.u+x.r*y.r*T[j];
  I g=I(38)+I(12)*(x.u+y.u)+I(2)*dot; // |6e0+x+y|²=38+12(u+v)+2 dot.
  I gss=I(2)-I(2)*(I(6)+x.u+y.u);
  I L=sq(x.r)+sq(y.r)+I(2)*x.r*y.r*T[j];
  K w=prod(x.wx,y.wy);
  joint=sum(joint,scal(therm(source(g,I(0),gss,I(4)*L/I(3)),w),W[j]));
 }
 cout<<setprecision(22);
 emit("coupled_inner_pair",I(0),joint);
 K h=prod(rawexp(I(3)*u),fpow(scaleF(7,u),2));
 K ctrl=prod(prod(rawexp(I(3)*u2),prod(scaleF(3,u2),fpow(scaleF(7,u2),3))),
 prod(prod(rawexp(I(3)*u3),fpow(scaleF(7,u3),4)),prod(rawexp(I(3)*u4),fpow(scaleF(7,u4),4))));
 for(int z=0;z<cases;z++){
  I pn=pp[z];S unary=source(I(10)+I(6)*u,I(6)*pn,I(-6)*u,I(36)*sq(pn));
  emit("literal_marked_leg",pn,arms[z]);
  emit("source_complete_patch",pn,therm(mult(mult(arms[z],joint),unary),prod(h,ctrl)));
 }
}
