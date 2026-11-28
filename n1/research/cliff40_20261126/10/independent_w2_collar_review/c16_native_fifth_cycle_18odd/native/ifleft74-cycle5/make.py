from pathlib import Path
D=Path('ifleft74-cycle5')
s=Path('ifleft74-cycle4/radial.cpp').read_text()
s=s.replace('A[i]=size(prod(ex0(2,u[i]),q3),w[i]);','A[i]=size(prod(ex0(2,u[i]),q2),w[i]);')
s=s.replace('C[i]=size(prod(ex0(3,u[i]),q2),w[i]);','C[i]=size(prod(ex0(3,u[i]),q),w[i]);')
a=s.index(' vector<K> G(n);')
s=s[:a]+''' vector<vector<K>> W(5,vector<K>(n));int f7n[]={2,3,4,2,1}, expn[]={4,3,2,4,5};
 for(int j=0;j<5;j++)for(int i=0;i<n;i++){
  K q=f7(u[i]),z=ex0(expn[j],u[i]);for(int p=0;p<f7n[j];p++)z=prod(z,q);
  W[j][i]=size(z,w[i]);
 }
 MK L0=HA[0];for(int j=0;j<5;j++)L0=mmk(diag(L0,id,W[j]),HA[0]);
 for(int l=0;l<=1;l++)for(int a:{-1,1})for(int c:{-1,1}){
  I ua=I(3*a)/I(5),uc=I(3*c)/I(5),rr=I(4)/I(5);
  vector<K> U(n);for(int i=0;i<n;i++)U[i]=size(kern(6,l,ua,u[i],rr,r[i]),I(256));
  for(int j=0;j<4;j++){
   vector<K> V(n);
   for(int k=0;k<n;k++)for(int i=0;i<n;i++)V[i]=add(V[i],prod(prod(U[k],W[j][k]),rd(HA[l],k*n+i)));
   U=move(V);
  }
  K Y{};
  for(int i=0;i<n;i++)Y=add(Y,prod(prod(U[i],W[4][i]),size(kern(6,l,u[i],uc,r[i],rr),I(256))));
  cout<<"corridor,"<<l<<","<<a<<","<<c;out(Y);
 }
''' +s[a:]
s=s.replace('setj(J,i,a[i]);','setj(J,i,prod(a[i],rd(L0,i)));')
(D/'radial.cpp').write_text(s)
