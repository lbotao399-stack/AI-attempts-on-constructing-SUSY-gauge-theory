from pathlib import Path
s=Path('native48_orbit_shell_sixth_hinge.cpp').read_text()
s=s[:s.index(' Mat K0{};')]+r'''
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
'''
Path('native48_orbit_shell_sixth_hinge_close.cpp').write_text(s)
