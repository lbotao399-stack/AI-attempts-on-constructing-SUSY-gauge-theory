#define main isolated_star_program
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
using Mat=array<array<K,25>,25>;
K quot(K a,K b){I t=a.a/b.a;return{t,(a.b-t*b.b)/b.a};}
Mat mm(Mat const&A,Mat const&B){Mat D{};for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int k=0;k<25;k++)D[i][j]=add(D[i][j],prod(A[i][k],B[k][j]));return D;}
K kern(int h0,int l,I u,I v,I ru,I rv){
 if(h0==8){
  I x=u*v,y=ru*rv,c1(1),c2(1),x1(1),k1(1);K K1{},K2{};
  for(int q=0;q<=24;q++){
   K1=add(K1,{c1*x1,I(q)*c1*x1});
   x1=x1*x;c1=c1/I(q+1);
  }
  for(int p=0;p<l;p++){c2=c2/I(2*p+3);k1=k1*y;}
  for(int j=0;j<=12;j++){
   K2=add(K2,{c2*k1,I(l+2*j)*c2*k1});
   c2=c2/I((2*j+2)*(2*l+2*j+3));k1=k1*sq(y);
  }
  return size(prod(K1,K2),I(1)/I(256));
 }
 I h=I(h0)+u+v,g=sq(h)+sq(ru)+sq(rv),zz=I(2)*ru*rv;
 I gm[26]{};I q(1);for(int j=1;j<=l;j++)q=q*I(j)/I(2*j+1);gm[l]=q;
 for(int m=l;m+2<26;m+=2)gm[m+2]=gm[m]*I((m+1)*(m+2))/I((m+2-l)*(m+l+3));
 I a[25],b[25];a[0]=b[0]=I(1);for(int t=1;t<=24;t++){a[t]=a[t-1]*g;b[t]=b[t-1]*zz;}
 K A{};
 for(int k=l;k<=24;k++){
  I B(1),x{};
  for(int m=0;m<=k;m++){
    if(m>=l&&(m-l)%2==0)x=x+B*a[k-m]*b[m]*gm[m];
    if(m!=k)B=B*I(k-m)/I(m+1);
  }
  I y=c[k]*x;A=add(A,{y,I(2*k)*y});
 }
 return size(A,I(1)/I(256));
}
#include <map>
#include <functional>
int main(int argc,char**argv){
 ifstream f(argv[1]);int n;f>>n;vector<I>u(n),w(n);
 for(int i=0;i<n;i++){u[i]=read(f);w[i]=read(f);}
 c[0]=I(1);for(int i=1;i<=24;i++)c[i]=c[i-1]/I(4*i*(i+1));
 I Cc[25][25]{};for(int i=0;i<=24;i++){Cc[i][0]=Cc[i][i]=I(1);for(int j=1;j<i;j++)Cc[i][j]=Cc[i-1][j-1]+Cc[i-1][j];}
 array<array<array<I,25>,25>,25> gg{};gg[0][0][0]=I(1);
 for(int s=0;s<24;s++)for(int i=0;i<=s;i++)for(int j=0;j<=s;j++){
  I x=gg[s][i][j];auto &A=gg[s+1];A[i][j]=A[i][j]+I(16)*x;A[i+1][j]=A[i+1][j]+I(20)*x;A[i][j+1]=A[i][j+1]+I(20)*x;A[i+1][j+1]=A[i+1][j+1]+I(8)*x;
 }
 Mat K0{};
 for(int p=0;p<=24;p++)for(int d=0;2*d<=p;d++){
  int s=p-2*d;array<array<I,25>,25> T{},H{};
  I z(1);for(int j=0;j<d;j++)z=z*I(64);
  I q=c[p]*Cc[p][2*d]*z/I(2*d+1);
  for(int i=0;i<=s;i++)for(int a=i+d;a<=24-d;a++)T[a][i]=Cc[24-i-2*d][a-i-d]/Cc[24][a];
  for(int a=0;a<25;a++)for(int j=0;j<=s;j++)for(int i=0;i<=s;i++)H[a][j]=H[a][j]+T[a][i]*gg[s][i][j];
  for(int a=0;a<25;a++)for(int b=0;b<25;b++){
   I t;for(int j=0;j<=s;j++)t=t+H[a][j]*T[b][j];
   t=t*q;K0[a][b]=add(K0[a][b],{t,I(2*p)*t});
  }
 }
 vector<array<I,25>> B(n);
 for(int i=0;i<n;i++){
  I x=(u[i]+I(1))/I(2),y=(I(1)-u[i])/I(2),a[25],b[25];a[0]=b[0]=I(1);
  for(int k=1;k<=24;k++){a[k]=a[k-1]*x;b[k]=b[k-1]*y;}
  for(int j=0;j<=24;j++)B[i][j]=Cc[24][j]*a[j]*b[24-j];
 }
 int h,b;f>>h>>b;assert(h==2&&b==4);vector<pair<int,int>>FS(b);for(auto &x:FS)f>>x.first>>x.second;
 Mat E{};
 vector<I>r(n);vector<K>D(n);
 for(int i=0;i<n;i++){
  r[i]=root(I(1)-sq(u[i]));
  K eq=ej({h,0,0},u[i],I(0),false).p;eq.b=eq.a*I(h)*(I(1)+u[i]);
  for(auto [r,s]:FS){assert(r==7&&s==1);auto d=F(I(r*r+1)+I(2*r*s)*u[i]);eq=prod(eq,{d[0],d[1]});}
  D[i]=size(eq,w[i]);
  for(int a=0;a<25;a++)for(int b=0;b<25;b++)E[a][b]=add(E[a][b],size(D[i],B[i][a]*B[i][b]));
 }
 Mat C=mm(mm(K0,E),K0);
 array<K,25> Old{};
 I pow36[25],pow28[25];pow36[0]=pow28[0]=I(1);
 for(int j=1;j<=24;j++){pow36[j]=I(36)*pow36[j-1];pow28[j]=I(28)*pow28[j-1];}
 for(int p=0;p<=24;p++)for(int j=0;j<=p;j++){
  I a=c[p]*Cc[p][j]*pow36[p-j]*pow28[j];
  for(int i=j;i<=24;i++){I x=a*Cc[i][j]/Cc[24][j];Old[i]=add(Old[i],{x,I(2*p)*x});}
 }
 K ref=quot(C[0][0],prod(Old[0],Old[0]));
 X lo=1,hi=1,der=0;auto ma=[](I x){return max(abs(x.a),abs(x.b));};
 for(int x=0;x<25;x++)for(int y=0;y<25;y++){
  K t=quot(quot(C[x][y],prod(Old[x],Old[y])),ref);lo=min(lo,t.a.a);hi=max(hi,t.a.b);der=max(der,ma(t.b));
 }
 cout<<setprecision(22)<<"B,"<<lo<<","<<hi<<","<<der<<endl;
 for(int l=0;l<=10;l++){
  K z{};
  for(int i=0;i<n;i++){
    K q=kern(6,l,I(3)/I(5),u[i],I(4)/I(5),r[i]);z=add(z,prod(prod(q,q),D[i]));
  }
  cout<<l<<","<<z.a.a<<","<<z.a.b<<","<<z.b.a<<","<<z.b.b<<endl;
 }

 for(int h:{6,8})for(int l=0;l<=3;l++){
   auto q=kern(h,l,I(3)/I(5),I(3)/I(5),I(4)/I(5),I(4)/I(5));
   cout<<"P"<<h<<","<<l<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b<<endl;
 }
}
