from pathlib import Path
s=Path('native48_orbit_shell_sixth_detpayload.cpp').read_text()
s=s.replace('int L=atoi(argv[2]);assert(L>=1&&L<=10);','int L=atoi(argv[2]);assert(L>=5&&L<=10);')
s=s.replace('  for(int i=0;i<n;i++){\n    V x=ext', '''  if(j==0){array<int,4> z{7,0,0,1};assert(std::count(A.begin(),A.end(),z)==2);A.erase(std::find(A.begin(),A.end(),z));}
  for(int i=0;i<n;i++){
    V x=ext''')
a=s.index(' for(int s=0;s<ns;s++){');b=s.index(' vector<int> v[3]',a)
s=s[:a]+''' for(int s=0;s<ns;s++){
  int l,z,h;f>>l>>z>>h;assert(h==6&&l==(s==0?1:s-1==0?0:2)&&z==(s==0?0:s==1?2:7));
  if(s)continue;
  for(int i=0;i<n;i++){
   K b{};for(int k=0;k<n;k++)b=add(b,size(prod(ker[h][0][i*n+k],D[l][k].p),w[k]));D[z][i]=vp(D[z][i],{b,{},{}});
  }
 }
'''+s[b:]
s=s[:s.index(' vector<vector<K>> U[2]')]+r'''
 auto from=[&](vector<K> const&A){MK x(n);for(int i=0;i<n*n;i++)setj(x,i,A[i]);return x;};
 auto wm=[&](MK const& a,vector<K> const& x){MK b(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int k=i*n+j;setj(b,k,prod(x[i],{Mp(a.p,k),Mp(a.k,k)}));}return b;};
 auto wc=[&](MK const& a,vector<K> const& x){MK b(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int k=i*n+j;setj(b,k,prod(x[j],{Mp(a.p,k),Mp(a.k,k)}));}return b;};
 auto pd=[&](int i){vector<K> x(n);for(int j=0;j<n;j++)x[j]=size(D[i][j].p,w[j]);return x;};
 MK mid=from(ker[6][0]);
 auto hinge=[&](int four){
  vector<K> wt(n);
  for(int i=0;i<n;i++){
   auto e=ej({four?2:4,0,0},u[i],I(0),false).p;
   if(!four)e.b=add(e,{I(0),I(4)*e.a}).b; // original first hinge centered +4 only.
   K f=un(7,0,0,1,u[i],r[i]).p;
   K g=prod(f,f);if(four)g=prod(g,g);
   wt[i]=size(prod(e,g),w[i]);
  }
  MK F=mmk(mid,wm(mid,wt)); // both existing ker convenience scales; explicitly restore.
  for(int i=0;i<n*n;i++)setj(F,i,size({Mp(F.p,i),Mp(F.k,i)},I(256*256)));
  return F;
 };
 MK Old=hinge(0),New=hinge(1);
 MK Stem=mmk(wc(mid,pd(v[2][1])),mid); // z -> d -> c, d is actually node 2 (not c)
 Stem=mmk(wc(mid,pd(2)),mid);
 auto S=mmk(wc(New,pd(0)),Stem); // boundary x -> shared z -> clean c.
 vector<MK> H,A1,A2,BB,sleft,sright;
 vector<vector<K>> U(L+1,vector<K>(n*n));
 for(int l=0;l<=L;l++){
   MK X(n);
   for(int e=0;e<4;e++){
    auto E=withrows(ker[ht[1][e]][l],e?v[1][e]:-1);
    if(e==0)X=std::move(E);else X=mmk(X,E);
   }
   for(int k=0;k<n*n;k++)U[l][k]={Mp(X.p,k),Mp(X.k,k)};
   A1.push_back(mmk(withrows(ker[6][l],-1),withrows(ker[8][l],v[0][3]))); // y to B
   A2.push_back(withrows(ker[8][l],a)); // A to mark.
   sleft.push_back(withrows(ker[8][l],-1));
   sright.push_back(withrows(ker[8][l],-1));
 }
 cout<<setprecision(22);
 int step=argc>=4?atoi(argv[3]):1;assert(step>=1);
 for(int i=0;i<n;i++){
  if(i%step&&i!=n/2)continue;
  vector<K> wp(n),wy(n);
  for(int j=0;j<n;j++){
   int k=i*n+j;wp[j]=prod(size(D[v[2][1]][j].p,w[j]),{Mp(S.p,k),Mp(S.k,k)});
   wy[j]=prod(pd(y)[j],{Mp(Old.p,k),Mp(Old.k,k)});
  }
  vector<vector<K>> V(L+1,vector<K>(n*n));
  for(int ell=0;ell<=L;ell++){
   auto X=mmk(sleft[ell],wm(sright[ell],wp));
   for(int k=0;k<n*n;k++)V[ell][k]={Mp(X.p,k),Mp(X.k,k)};
  }
  K result{},curve{};
  for(int ell=0;ell<=L;ell++){
   vector<K> W(n*n);
   for(int p=0;p<=L;p++)for(int m=abs(ell-p);m<=min(L,ell+p);m+=2){
    I coef=gaunt(p,m,ell)*I((2*p+1)*(2*m+1));
    for(int j=0;j<n;j++)for(int k=0;k<n;k++)W[j*n+k]=add(W[j*n+k],size(prod(V[m][k*n+j],U[p][k*n+j]),coef));
   }
   auto X=mmk(mmk(A1[ell],wm(from(W),pd(b))),A2[ell]);
   for(int j=0;j<n;j++)for(int k=0;k<n;k++){
    int t=j*n+k;K p=prod({Mp(X.p,t),Mp(X.k,t)},ker[6][ell][t]);
    K z=size(prod(p,wy[j]),I(2*ell+1)*w[k]);
    result=add(result,prod(z,D[q][k].p));curve=add(curve,prod(z,D[q][k].s));
   }
  }
  cout<<i<<","<<result.a.a<<","<<result.a.b<<","<<result.b.a<<","<<result.b.b<<","<<curve.a.a<<","<<curve.a.b<<","<<curve.b.a<<","<<curve.b.b<<"\n";
 }
 cerr<<"center "<<off+4<<" ; raw divisor 256^13\n";
}
'''
s=s.replace('MK Stem=mmk(wc(mid,pd(v[2][1])),mid); // z -> d -> c, d is actually node 2 (not c)\n Stem=mmk(wc(mid,pd(2)),mid);', 'MK Stem=mmk(wc(mid,pd(2)),mid); // z -> d -> c, d is node 2.')
s=s.replace('vector<K> wp(n),wy(n);','vector<K> wp(n),wy(n),yy=pd(y);').replace('wy[j]=prod(pd(y)[j],','wy[j]=prod(yy[j],')
Path('native48_orbit_shell_sixth_interface84_detmono.cpp').write_text(s)
