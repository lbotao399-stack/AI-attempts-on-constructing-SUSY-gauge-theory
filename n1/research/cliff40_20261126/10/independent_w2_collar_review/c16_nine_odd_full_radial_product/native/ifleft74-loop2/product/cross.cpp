#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <sstream>
using Box6=array<I,6>;
int main(int argc,char**argv){
 assert(argc==3);ifstream a(argv[1]),b(argv[2]);string x,y;
 Box6 col{};I ch[49][49]{};
 for(int n=0;n<=48;n++)for(int i=0;i<=n;i++)ch[n][i]=i==0||i==n?I(1):ch[n-1][i-1]+ch[n-1][i];
 vector<Box6> q(4*13*145);int row=0;
 auto read=[](string v){
  replace(v.begin(),v.end(),',',' ');
  replace(v.begin(),find(v.begin(),v.end(),' '),'-',' ');
  stringstream s(v);int i,j,k;string c;X zz,l,h;
  s>>i>>j>>k>>c>>zz>>zz;int d=c=="z"?0:c=="x"?1:c=="y"?2:c=="diag"?3:-1;assert(d>=0);
  Box6 z;for(auto &p:z){s>>l>>h;assert(!s.fail());p=I(down(l),up(h));}
  return pair<array<int,4>,Box6>{{d,k,j,i},z};
 };
 auto out=[](string label,Box6 const &z){cout<<label<<",0,0";for(auto q:z)cout<<","<<q.a<<","<<q.b;cout<<"\n";};
 cout<<setprecision(22);string names[]={"z","x","y","diag"};
 while(getline(a,x)){
  assert(getline(b,y));
  auto [v,L]=read(x);auto [w,H]=read(y);assert(v==w);
  auto[d,k,j,i]=v;
  assert(d==row/(145*49*13)&&k==row/(145*49)%13&&j==row/145%49&&i==row%145);row++;
  Box6 M;
  for(int f=0;f<6;f++){M[f]=I(max(L[f].a,H[f].a),min(L[f].b,H[f].b));assert(M[f].a<=M[f].b);}
  I ww=ch[48][j]*I(0x1p-48);
  auto &q1=q[(d*13+k)*145+i];for(int f=0;f<6;f++)q1[f]=q1[f]+M[f]*ww;
  if(i==0||i==144)out(string(i==0?"lo-":"hi-")+to_string(j)+"-"+to_string(k)+"-"+names[d],M);
 }
 assert(!getline(b,y)&&row==4*13*49*145);
 for(int d=0;d<4;d++)for(int k=0;k<13;k++)for(int i=0;i<145;i++)
  out("mid-"+to_string(i)+"-"+to_string(k)+"-"+names[d],q[(d*13+k)*145+i]);
 cerr<<"all component overlap "<<row<<" rows "<<6*row<<" intervals\n";
}
