#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <sstream>
using Jtight=array<I,6>;
constexpr int M=145,N0=49,A0=13;
int ix(int i,int j,int k){return (i*N0+j)*A0+k;}
I H(I a,I b){return {min(a.a,b.a),max(a.b,b.b)};}
int main(int argc,char**argv){
 assert(argc==7);int den=atoi(argv[3]),side=atoi(argv[4]); assert(den>=2&&(side==0||side==1));
 int aa=atoi(argv[5]),bb=atoi(argv[6]);assert(aa>=0&&bb>0&&aa<bb&&((long long)aa*den+bb)<(long long)bb*den);
 I lo=I(aa)/I(bb),hi=lo+I(1)/I(den);
 I W[M][M]{};
 for(int i=0;i<M;i++){
  W[i][0]=I(1);
  for(int k=0;k<M-1;k++){
   I q=k<i?hi:lo,mq=I(1)-q;
   for(int j=k+1;j>=1;j--)W[i][j]=W[i][j]*mq+W[i][j-1]*q;
   W[i][0]=W[i][0]*mq;
  }
 }
 X ch[A0][A0]={};for(int n=0;n<A0;n++)for(int m=0;m<=n;m++)ch[n][m]=m==0||n==m?1:ch[n-1][m-1]+ch[n-1][m];
 vector<Jtight> T(M*N0*A0);
 ifstream ff(argv[1]),fd(argv[2]);I D1[M],D2[N0],D3[A0];
 auto scalarIn=[&](){X x;fd>>x;assert(x>0);return I(down(x),up(x));};
 for(auto &x:D1)x=scalarIn();for(auto &x:D2)x=scalarIn();for(auto &x:D3)x=scalarIn();
 string line;int n=0;
 while(getline(ff,line)){
  size_t sep=line.find(','); if(line[sep-1]!='z')continue;
  replace(line.begin(),line.begin()+sep,'-',' ');replace(line.begin(),line.end(),',',' ');
  stringstream s(line);int i,j,k;string z;X skip;
  s>>i>>j>>k>>z>>skip>>skip;assert(z=="z");
  for(auto &v:T[ix(i,j,k)]){X a,b;s>>a>>b;assert(!s.fail()&&a<=b);v=I(down(a),up(b))*I(1e-90L);}
  n++;
 }
 assert(n==M*N0*A0);
 if(side)for(int i=0;i<M;i++)for(int j=0;j<N0;j++){
  Jtight w[13];for(int k=0;k<A0;k++)w[k]=T[ix(i,j,k)];
  for(int k=0;k<A0;k++)for(int l=0;l<6;l++){
   I sum{};for(int u=k;u<A0;u++)sum=sum+w[u][l]*I((u%2?-1:1)*ch[12-k][u-k]);
   T[ix(i,j,k)][l]=sum;
  }
 }
 X hiZ=0;X ma[6]{};
 for(int i=0;i<M;i++)for(int j=0;j<N0;j++)for(int k=0;k<A0;k++){
  auto &row=T[ix(i,j,k)];auto v=row[0]/(D1[i]*D2[j]*D3[k]);hiZ=max(hiZ,v.b);
 }
 for(int i=0;i<M;i++)for(int j=0;j<N0;j++)for(int k=0;k<A0;k++){
  X e=(I(1.03e-9L)*I(hiZ)*D1[i]*D2[j]*D3[k]).b;
  auto &row=T[ix(i,j,k)];
  for(int u=0;u<6;u++){row[u]=row[u]+I(-e,e);ma[u]=max(ma[u],max(abs(row[u].a),abs(row[u].b)));}
 }
 I b(inf,-inf),a=b,c=b,d=b;
 for(int j=0;j<N0;j++)for(int k=0;k<A0;k++)for(int i=0;i<M;i++){
  Jtight out{};
  for(int h=0;h<M;h++){
   auto &row=T[ix(h,j,k)];
   for(int u=0;u<5;u++)out[u]=out[u]+row[u]*W[i][h];
  }
  assert(out[0].a>0);
  I bi=out[1]/out[0],ai=out[2]/out[0],mi=out[3]/out[0],ui=out[4]/out[0];
  b=H(b,bi);a=H(a,ai);c=H(c,ui-sq(ai));d=H(d,mi-ai*bi);
 }
 cout<<setprecision(22)<<aa<<","<<bb<<","<<den<<","<<side;
 for(auto z:{b,a,c,d})cout<<","<<z.a<<","<<z.b;
 cout<<"\n";
}
