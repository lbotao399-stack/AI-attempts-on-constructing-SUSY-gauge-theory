#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
struct P{int d,e;vector<I> v;P(int x,int y):d(x),e(y),v((x+1)*(y+1)){}I& a(int i,int j){return v[i*(e+1)+j];}I a(int i,int j)const{return v[i*(e+1)+j];}};
I choose[440][440];
vector<vector<I>> multweights(int n,int m){
 vector<vector<I>> W(n+1,vector<I>(m+1));
 for(int i=0;i<=n;i++)for(int j=0;j<=m;j++)W[i][j]=choose[n][i]*choose[m][j]/choose[n+m][i+j];
 return W;
}
P pprod(P const&a,P const&b){
 P c(a.d+b.d,a.e+b.e);
 auto u=multweights(a.d,b.d),v=multweights(a.e,b.e);
 for(int i=0;i<=a.d;i++)for(int j=0;j<=b.d;j++)for(int x=0;x<=a.e;x++)for(int y=0;y<=b.e;y++)
  c.a(i+j,x+y)=c.a(i+j,x+y)+a.a(i,x)*b.a(j,y)*u[i][j]*v[x][y];
 return c;
}
P addp(P a,P const&b,I k){
 assert(a.d==b.d&&a.e==b.e);for(size_t i=0;i<a.v.size();i++)a.v[i]=a.v[i]+k*b.v[i];return a;
}
int main(int argc,char ** argv){
 assert(argc==2);ifstream in(argv[1]); int h=144,k=12;
 for(int n=0;n<=3*h;n++)for(int i=0;i<=n;i++)choose[n][i]=(i==0||i==n)?I(1):choose[n-1][i-1]+choose[n-1][i];
 vector<P> num;P den(3*h,3*k);
 for(int dir=0;dir<4;dir++){
  P Z(h,k),K(h,k),S(h,k),M(h,k),U(h,k),T(h,k);
  for(P*p:{&Z,&K,&S,&M,&U,&T})for(auto &q:p->v)q=read(in);
  auto ZZ=pprod(Z,Z);
  if(!dir)den=pprod(ZZ,Z);
  auto p1=pprod(T,ZZ),p2=pprod(pprod(K,U),Z),p3=pprod(pprod(S,M),Z),p4=pprod(pprod(S,S),K);
  num.push_back(addp(addp(addp(p1,p2,I(-1)),p3,I(-2)),p4,I(2)));
 }
 P off=addp(addp(num[3],num[0],I(-1)/I(2)),num[1],I(-1)/I(2));
 X hi=-INFINITY,xlo=INFINITY,xhi=-INFINITY,zlo=INFINITY,zhi=-INFINITY,offhi=0;
 for(size_t j=0;j<den.v.size();j++){
  I p=den.v[j];assert(p.a>0);
  I a=num[0].v[j]/p,b=num[1].v[j]/p,c=num[2].v[j]/p,t=off.v[j]/p;
  X r=max(abs(t.a),abs(t.b));offhi=max(offhi,r);
  hi=max(hi,max(max(up(a.b+r),up(b.b+r)),c.b));
  xlo=min(xlo,b.a);xhi=max(xhi,b.b);zlo=min(zlo,a.a);zhi=max(zhi,a.b);
 }
 cout<<setprecision(22)<<"upper_continuum "<<hi<<" Gxz "<<offhi<<" x "<<xlo<<" "<<xhi<<" z "<<zlo<<" "<<zhi<<"\n";
}
