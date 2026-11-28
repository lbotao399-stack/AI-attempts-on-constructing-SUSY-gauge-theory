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

 int h,b;f>>h>>b;assert(h==4&&b==2);vector<pair<int,int>>FS(b);for(auto &x:FS)f>>x.first>>x.second;
 vector<I> r2(n);vector<K>D(n);
 for(int i=0;i<n;i++){
  r2[i]=I(1)-sq(u[i]);K eq=ej({h,0,0},u[i],I(0),false).p;eq.b=eq.a*I(h)*(I(1)+u[i]);
  for(auto [r,s]:FS){assert(r==7&&s==1);auto d=F(I(r*r+1)+I(2*r*s)*u[i]);eq=prod(eq,{d[0],d[1]});}
  D[i]=size(eq,w[i]);
 }
 cout<<setprecision(22);
 for(int l=0;l<=2;l++){
  int top=24-l;Mat K0{};I gmom[25]{};gmom[l]=I(1);
  for(int m=1;m<=l;m++)gmom[l]=gmom[l]*I(m)/I(2*m+1);
  for(int m=l;m+2<=24;m+=2)gmom[m+2]=gmom[m]*I((m+1)*(m+2))/I((m+2-l)*(m+l+3));
  for(int p=l;p<=24;p++)for(int d=0;l+2*d<=p;d++){
   int ss=p-l-2*d;array<array<I,25>,25> T{},H{};
   I z(1<<l);for(int j=0;j<d;j++)z=z*I(64);
   I q=c[p]*Cc[p][l+2*d]*z*gmom[l+2*d];
   for(int i=0;i<=ss;i++)for(int a=i+d;a<=top-d;a++)T[a][i]=Cc[top-i-2*d][a-i-d]/Cc[top][a];
   for(int a=0;a<=top;a++)for(int j=0;j<=ss;j++)for(int i=0;i<=ss;i++)H[a][j]=H[a][j]+T[a][i]*gg[ss][i][j];
   for(int a=0;a<=top;a++)for(int b=0;b<=top;b++){
    I t;for(int j=0;j<=ss;j++)t=t+H[a][j]*T[b][j];
    t=t*q;K0[a][b]=add(K0[a][b],{t,I(2*p)*t});
   }
  }
  Mat E{};
  for(int i=0;i<n;i++){
   I x=(I(1)+u[i])/I(2), y=(I(1)-u[i])/I(2),a[25],b[25],bb[25],rr(1);
   a[0]=b[0]=I(1);for(int j=1;j<=top;j++){a[j]=a[j-1]*x;b[j]=b[j-1]*y;}
   for(int j=0;j<l;j++)rr=rr*r2[i];
   for(int j=0;j<=top;j++)bb[j]=Cc[top][j]*a[j]*b[top-j];
   for(int j=0;j<=top;j++)for(int k=0;k<=top;k++)E[j][k]=add(E[j][k],size(D[i],rr*bb[j]*bb[k]));
  }
  Mat C=mm(mm(K0,E),K0);
  for(int i=0;i<=top;i++)for(int j=0;j<=top;j++)
   cout<<l<<","<<i<<","<<j<<","<<C[i][j].a.a<<","<<C[i][j].a.b<<","<<C[i][j].b.a<<","<<C[i][j].b.b<<"\n";
 }
}
