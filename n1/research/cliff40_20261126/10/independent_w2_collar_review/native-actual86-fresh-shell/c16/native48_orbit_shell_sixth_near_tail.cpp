#define main isolated_star_program
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
using Mat=array<array<K,25>,25>;
K quot(K a,K b){I t=a.a/b.a;return{t,(a.b-t*b.b)/b.a};}
Mat mm(Mat const&A,Mat const&B){Mat D{};for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int k=0;k<25;k++)D[i][j]=add(D[i][j],prod(A[i][k],B[k][j]));return D;}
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
 cout<<setprecision(22);
 for(int p=0;p<2;p++){
  Mat C=K0;
  for(int j=0;j<(p==0?3:5);j++){
   int h,b;f>>h>>b;vector<pair<int,int>>A(b);for(auto &x:A)f>>x.first>>x.second;Mat E{};
   for(int i=0;i<n;i++){
    K eq=ej({h,0,0},u[i],I(0),false).p;eq.b=eq.a*I(h)*(I(1)+u[i]);
    for(auto [r,s]:A){auto d=F(I(r*r+1)+I(2*r*s)*u[i]);eq=prod(eq,{d[0],d[1]});}eq=size(eq,w[i]);
    for(int a=0;a<25;a++)for(int b=0;b<25;b++)E[a][b]=add(E[a][b],size(eq,B[i][a]*B[i][b]));
   }
   C=mm(mm(C,E),K0);
  }
  X e0=0,e1=0,score=0;int im=0,jm=0,ik=0,jk=0;
  auto ma=[](I y){return max(abs(y.a),abs(y.b));};
  for(int i=0;i<25;i++)for(int j=0;j<25;j++){
   K A=quot(prod(C[i][0],C[0][j]),C[0][0]);I d=(C[i][j].a-A.a)/A.a,dk=(C[i][j].b-A.b)/A.a;
   if(ma(d)>e0){e0=ma(d);im=i;jm=j;}
   if(ma(dk)>e1){e1=ma(dk);ik=i;jk=j;}
   score=max(score,ma(C[i][j].b/C[i][j].a));
  }
  cout<<p<<","<<e0<<","<<e1<<","<<score<<","<<im<<","<<jm<<","<<ik<<","<<jk<<"\n";
 }
}
