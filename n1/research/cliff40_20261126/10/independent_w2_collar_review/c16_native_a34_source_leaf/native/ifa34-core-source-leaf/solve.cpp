#define main earlier_star
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <string>
I rq(const char*p){string s=p;auto c=s.find('/');auto r=[](string z){long long n=stoll(z);X a=n;return n==0?I(0):I(down(a),up(a));};return c==string::npos?r(s):r(s.substr(0,c))/r(s.substr(c+1));}
I ct[27][27], df[55];
K polys(I g,int m,int q){
 K out{};I a(1);
 for(int j=m+q;j<=24;j++){
  I z=c[j]*a*ct[j-q][m];for(int k=0;k<q;k++)z=z*I(j-k);
  out=add(out,K{z,z*I(2*j)});a=a*g;
 }
 return out;
}
int main(int argc,char**argv){
 assert(argc==13);
 I ax[3][3],xr=rq(argv[2]),cr=rq(argv[6]);
 for(int i=0;i<3;i++){ax[0][i]=I(2)*rq(argv[3+i]);ax[1][i]=I(2)*rq(argv[7+i]);ax[2][i]=rq(argv[10+i]);}
 I xp{};for(int i=0;i<3;i++)xp=xp-ax[0][i]*ax[2][i];
 c[0]=I(1);for(int i=1;i<=24;i++)c[i]=c[i-1]/I(4*i*(i+1));
 df[0]=df[1]=I(1);for(int i=2;i<55;i++)df[i]=df[i-2]*I(i);
 for(int n=0;n<27;n++)for(int m=0;m<=n;m++)ct[n][m]=m==0||n==m?I(1):ct[n-1][m-1]+ct[n-1][m];
 I g[3][3];for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int l=0;l<3;l++)g[i][j]=g[i][j]+ax[i][l]*ax[j][l];
 I Q[25][25][3]{}, M[25][25][3]{};
 Q[0][0][0]=M[0][0][0]=I(1);
 for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int k=0;k<3;k++){
  if(i+j+k==0||(i+j+k)%2)continue;
  I z{};if(i){
   if(i>=2)z=z+I(i-1)*g[0][0]*Q[i-2][j][k];
   if(j)z=z+I(j)*g[0][1]*Q[i-1][j-1][k];
   if(k)z=z+I(k)*g[0][2]*Q[i-1][j][k-1];
  }else if(j){
   if(j>=2)z=z+I(j-1)*g[1][1]*Q[i][j-2][k];
   if(k)z=z+I(k)*g[1][2]*Q[i][j-1][k-1];
  }else if(k>=2)z=I(k-1)*g[2][2]*Q[i][j][k-2];
  Q[i][j][k]=z;M[i][j][k]=z/df[i+j+k+1];
 }
 ifstream f(argv[1]);int N0,A,B;f>>N0>>A>>B;assert(N0==145||N0==151);K out[3]{};
 for(int row=0;row<N0;row++){
  I u=read(f),w=read(f),r=I(1)-sq(u),p[27];p[0]=I(1);for(int i=1;i<27;i++)p[i]=p[i-1]*r;
  auto q=F(I(50)+I(14)*u);K aux=size(prod(ej({5,0,0},u,I(0),false).p,K{q[0],q[1]}),w);
  I G=I(38)+I(12)*xr+I(2)*(I(6)+xr)*u,H=I(38)+I(12)*cr+I(2)*(I(6)+cr)*u, gss=I(-10)-I(2)*(xr+u);
  K L[25],R[25],R1[25],R2[25];
  for(int i=0;i<25;i++){R[i]=polys(G,i,0);R1[i]=polys(G,i,1);R2[i]=polys(G,i,2);L[i]=polys(H,i,0);}
  K z[3]{};
  for(int i=0;i<25;i++)for(int j=0;j<25;j++){
   K t=prod(L[j],R1[i]),v=prod(L[j],R2[i]);int n=i+j;
   if(n%2==0){
    I d=p[n/2]*M[i][j][0], d2=p[(n+2)/2]*M[i][j][2];
    z[0]=add(z[0],size(prod(L[j],R[i]),d));
    z[1]=add(z[1],size(t,xp*d));
    z[2]=add(z[2],add(size(t,gss*d),size(v,sq(xp)*d+I(4)*d2)));
   }else{
    I d=p[(n+1)/2]*M[i][j][1];
    z[1]=add(z[1],size(t,I(-2)*d));
    z[2]=add(z[2],size(v,I(-4)*xp*d));
   }
  }
  for(int i=0;i<3;i++)out[i]=add(out[i],prod(aux,z[i]));
 }
 cout<<setprecision(22)<<out[0].a.a<<","<<out[0].a.b<<","<<out[0].b.a<<","<<out[0].b.b;
 for(int i=1;i<3;i++)cout<<","<<out[i].a.a<<","<<out[i].a.b<<","<<out[i].b.a<<","<<out[i].b.b;
 cout<<"\n";
}
