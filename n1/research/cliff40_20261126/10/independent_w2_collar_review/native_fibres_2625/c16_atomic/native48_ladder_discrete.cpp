#include <Accelerate/Accelerate.h>
#include <array>
#include <vector>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <chrono>
#include <algorithm>
#include <cassert>
using namespace std;
using Q=array<double,4>; using J=array<double,6>;
J add(J a,J b){for(int i=0;i<6;i++)a[i]+=b[i];return a;}
J mul(J a,J b){J z={};for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i/3+j/3<2&&i%3+j%3<3)z[i+j]+=a[i]*b[j];return z;}
struct Star{int a,b,c,d;array<int,8> x,sg;array<double,8> th;};
Q rot(Q q){return {-q[1],q[0],-q[3],q[2]};}
J star(const Star &f,Q a,Q b){
 Q aa={},bb={},cc={}; Q e={1,0,0,0};
 for(int j=0;j<8;j++){Q q=f.x[j]==0?a:f.x[j]==1?b:e;Q r=rot(q);double s=f.sg[j],t=f.th[j];for(int h=0;h<4;h++){aa[h]+=s*q[h];bb[h]+=s*t*r[h];cc[h]-=s*t*t*q[h];}}
 J g={};for(int h=0;h<4;h++){g[0]+=aa[h]*aa[h];g[1]+=2*aa[h]*bb[h];g[2]+=bb[h]*bb[h]+aa[h]*cc[h];}
 J p={1,0,0,0,0,0},z=p;double cf=1;
 for(int n=1;n<=36;n++){p=mul(p,g);cf/=4.*n*(n+1);J r={};for(int i=0;i<3;i++){r[i]=cf*p[i];r[i+3]=2*n*r[i];}z=add(z,r);}
 return z;
}
vector<Q> cloud(int d){vector<Q> x;for(int i=0;i<4;i++)for(int s:{-1,1}){Q a={};a[i]=s;x.push_back(a);}
 vector<Q> z=x;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int s:{-1,1})for(int t:{-1,1}){Q a={};a[i]=s/sqrt(2.);a[j]=t/sqrt(2.);z.push_back(a);}
 if(d==8)return x;if(d==32)return z;
 if(d==24){z.erase(z.begin(),z.begin()+8);return z;}
 if(d==16||d==48){if(d==16)z.clear();for(int bits=0;bits<16;bits++){Q a;for(int j=0;j<4;j++)a[j]=((bits>>j&1)?1:-1)*.5;z.push_back(a);}return z;}
 #ifdef DEBUG
 assert(false);
 #endif
 return z;
}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int argc,char**argv){
 int d=atoi(argv[1]),M=d*d; bool dense=argc>2; int n;cin>>n;assert(n==176);
 vector<Q> x=cloud(d);assert((int)x.size()==d);
 vector<Star> F(n);for(auto &f:F){cin>>f.a>>f.b>>f.c>>f.d;for(int j=0;j<8;j++)cin>>f.x[j]>>f.sg[j]>>f.th[j];}
 vector<J> W(16*M,J{1,0,0,0,0,0}), H(2*16*M,J{1,0,0,0,0,0});
 for(auto &f:F)for(int a=0;a<d;a++)for(int b=0;b<d;b++){
  const J v=star(f,x[f.a==f.c&&f.b==f.d?(f.a==0?a:b):a],x[b]);
  auto &z=(f.a==f.c&&f.b!=f.d)?H[(16*f.a+f.b)*M+d*a+b]:W[f.b*M+d*a+b];z=mul(z,v);
 }
 double build=now(),peak=0.,mm=0.;vector<double> B[6],C[6],temp(M*M),r1(M),r2(M),K(M*M);
 for(int j=0;j<6;j++){B[j].assign(M*M,0.);C[j].assign(M*M,0.);}
 for(int a=0;a<M;a++)B[0][a*M+a]=1;
 for(int t=15;t>=0;t--){
  double ti=now();
  for(auto &v:C)fill(v.begin(),v.end(),0.);
  for(int i=0;i<6;i++)for(int j=0;j<6;j++){
   if(i/3+j/3>=2||i%3+j%3>=3)continue;
   double amax=0,bmax=0;for(int a=0;a<M;a++){r1[a]=H[t*M+a][i];r2[a]=H[(16+t)*M+a][j];amax=max(amax,abs(r1[a]));bmax=max(bmax,abs(r2[a]));}
   if(amax==0||bmax==0)continue;
   for(int h=0;h<6;h++){if((i+j)/3+h/3>=2||(i+j)%3+h%3>=3)continue;
    if(dense){for(int a=0;a<M;a++)for(int b=0;b<M;b++)K[a*M+b]=r1[(a/d)*d+b/d]*r2[(a%d)*d+b%d];cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,M,M,M,1,K.data(),M,B[h].data(),M,1,C[i+j+h].data(),M);}
    else {cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,d,d*M,d,1,r1.data(),d,B[h].data(),d*M,0,temp.data(),d*M);
    for(int a=0;a<d;a++)cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,d,M,d,1,r2.data(),d,temp.data()+a*d*M,M,1,C[i+j+h].data()+a*d*M,M);}
   }
  }
  double sc=0.;for(int a=0;a<M;a++)for(int b=0;b<M;b++){J w,q;for(int j=0;j<6;j++)q[j]=C[j][a*M+b];w=mul(W[t*M+a],q);for(int j=0;j<6;j++)B[j][a*M+b]=w[j];sc=max(sc,B[0][a*M+b]);}
  for(auto &v:B)for(auto &s:v)s/=sc;
  double dt=now()-ti;peak=max(peak,dt);mm+=dt;
 }
 J z={};for(int j=0;j<6;j++)for(int a=0;a<M;a++)z[j]+=B[j][a*M+a];double qss=2*z[2]/z[0]-pow(z[1]/z[0],2);
 double q=2*z[5]/z[0]-2*z[2]*z[3]/pow(z[0],2)-2*(z[1]/z[0])*(z[4]/z[0]-z[1]*z[3]/pow(z[0],2));
 cout<<setprecision(17)<<"{\"atoms\":"<<d<<",\"rung_state\":"<<M<<",\"factors\":"<<n<<",\"dense\":"<<(dense?"true":"false")<<",\"assets_bytes\":"<<((16*3*M*6+(12+2)*M*M+2*M)*8ull)<<",\"max_step_sec\":"<<peak<<",\"cyclic_sec\":"<<mm<<",\"d_s\":"<<z[1]/z[0]<<",\"d_ss\":"<<qss<<",\"d_k\":"<<z[3]/z[0]<<",\"d_kss\":"<<q<<"}\n";
}
