#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
#include <string>
I rq(const char *s){
 string a(s);auto p=a.find('/');
 if(p==string::npos)return I(stoll(a));
 return I(stoll(a.substr(0,p)))/I(stoll(a.substr(p+1)));
}
I bin[50][50],fact[50],oddf[51];
I pw(I a,int t){I r(1);for(int i=0;i<t;i++)r=r*a;return r;}
int main(int argc,char**argv){
 assert(argc==10);I a[4],b[4];for(int i=0;i<4;i++){a[i]=rq(argv[i+2]);b[i]=rq(argv[i+6]);}
 I op{},oa{},ob{},aa{},bb{};for(int i=1;i<4;i++){op=op+I(4)*a[i]*b[i];oa=oa+I(4)*sq(a[i]);ob=ob+I(4)*sq(b[i]);} 
 for(int i=0;i<4;i++){aa=aa+sq(a[i]);bb=bb+sq(b[i]);}
 assert(aa.a<=1&&aa.b>=1&&bb.a<=1&&bb.b>=1);
 fact[0]=I(1);for(int i=1;i<50;i++)fact[i]=fact[i-1]*I(i);
 oddf[0]=oddf[1]=I(1);for(int i=2;i<51;i++)oddf[i]=oddf[i-2]*I(i);
 for(int n=0;n<50;n++)for(int m=0;m<=n;m++)bin[n][m]=(m==0||m==n)?I(1):bin[n-1][m-1]+bin[n-1][m];
 I angular[25][25];
 for(int m=0;m<25;m++)for(int n=0;n<25;n++)if((m+n)%2==0){
  I v;
  for(int c=m%2;c<=min(m,n);c+=2){
   I pair=bin[m][c]*bin[n][c]*fact[c]*oddf[max(0,m-c-1)]*oddf[max(0,n-c-1)];
   v=v+pair*pw(op,c)*pw(oa,(m-c)/2)*pw(ob,(n-c)/2);
  }
  angular[m][n]=v/oddf[m+n+1];
 }
 c[0]=I(1);for(int i=1;i<=24;i++)c[i]=c[i-1]/I(4*i*(i+1));
 auto polys=[&](I q){
  array<K,25>A{};for(int n=0;n<=24;n++){
   I p(1);for(int j=n;j<=24;j++){
    I z=c[j]*p*bin[j][n];A[n]=add(A[n],K{z,z*I(2*j)});p=p*q;
   }
  }return A;
 };
 ifstream f(argv[1]);int N0,g0,s0;f>>N0>>g0>>s0;assert(N0>=145);
 K result{},leftPortalOnly{};
 for(int ix=0;ix<N0;ix++){
  I u=read(f),w=read(f),rr=I(1)-sq(u),rv[25];rv[0]=I(1);
  for(int i=1;i<25;i++)rv[i]=rv[i-1]*rr;
  auto A=polys(I(38)+I(12)*a[0]+I(2)*(I(6)+a[0])*u);
  auto B=polys(I(38)+I(12)*b[0]+I(2)*(I(6)+b[0])*u);
  K both{};I PK{};
  for(int m=0;m<25;m++)for(int n=m%2;n<25;n+=2){
   I g=angular[m][n]*rv[(m+n)/2];both=add(both,size(prod(A[m],B[n]),g));
   PK=PK+A[m].b*B[n].a*g;
  }
  auto G=F(I(50)+I(14)*u);K f7{G[0],G[1]};
  auto E3=F(I(10)+I(6)*u);K f3{E3[0],E3[1]}; K f7_2=prod(f7,f7);
  K aux=size(prod(ej({1,0,0},u,I(0),false).p,prod(f3,prod(f7_2,f7_2))),w);
  result=add(result,prod(both,aux));leftPortalOnly.b=leftPortalOnly.b+PK*aux.a;
 }
 #ifndef __FAST_MATH__
 cout<<setprecision(22)<<result.a.a<<","<<result.a.b<<","<<result.b.a<<","<<result.b.b<<","<<leftPortalOnly.b.a<<","<<leftPortalOnly.b.b<<"\n";
 #else
 assert(false);
 #endif
}
