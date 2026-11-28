from pathlib import Path
s=Path('native48_orbit_shell_sixth_interface84_nearmono.cpp').read_text()
s=s.replace('  for(int i=0;i<n;i++){\n   Loc q=ex', '''  if(j==21){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}
  for(int i=0;i<n;i++){
   Loc q=ex''')
s=s.replace('vector<Y> M(n);','vector<Y> M(n*n);').replace('M[j]=ya(M[j],yf(fA[i]', 'M[i*n+j]=ya(M[i*n+j],yf(fA[i]')
a=s.index('  auto step=');b=s.index('  vector<Y> contact',a)
s=s[:a]+r'''
  auto step=[&](vector<Y> a,int fac){
   MK Z(n),S(n),B(n);for(int j=0;j<n*n;j++){setj(Z,j,a[j].z);setj(S,j,a[j].ss);}
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)setj(B,i*n+j,size(prod(Vv[fac].local[i].z,kernels[6][ell][i*n+j]),w[i]));
   Z=mmk(Z,B);S=mmk(S,B);
   for(int j=0;j<n*n;j++){a[j].z={Mp(Z.p,j),Mp(Z.k,j)};a[j].ss={Mp(S.p,j),Mp(S.k,j)};}return a;
  };
  M=step(M,cyc[rc]);M=step(M,p);
'''+s[b:]
s=s.replace('  vector<Y> contact(n);','  for(int a0=0;a0<n;a0++){').replace('contact[j]=yf(M[j],prod(Tail[j].z,cut));','auto contact=yf(M[a0*n+j],prod(Tail[j].z,cut));').replace('   if(ell==0)restored=ya(restored,yf(contact[j],size(F7,w[j])));','   auto x=ym(contact,w[j]);\n   cout<<j<<","<<a0;for(auto q:{x.z,x.ss})cout<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b;cout<<endl;')
a=s.index('  for(int j=0;j<n;j++){\n   auto x=ym(contact[j]')
s=s[:a]+'  }\n }\n cerr<<"near k center "<<offset<<endl;\n}\n'
Path('native48_orbit_shell_sixth_interface85_near.cpp').write_text(s)
s=Path('native48_orbit_shell_sixth_interface84_detmono.cpp').read_text()
s=s.replace('  if(j==0){','  if(j==6){array<int,4> z{3,0,0,1};assert(std::count(A.begin(),A.end(),z)==1);A.erase(std::find(A.begin(),A.end(),z));}\n  if(j==0){')
s=s.replace('for(int h:{6,8})','for(int h:{2,6,8})')
a=s.index(' MK Old=hinge(0),New=hinge(1);')
s=s[:a]+r'''
 vector<K> wt(n);
 for(int i=0;i<n;i++)wt[i]=size(prod(ej({2,0,0},u[i],I(0),false).p,prod(un(3,0,0,1,u[i],r[i]).p,un(5,0,0,-1,u[i],r[i]).p)),w[i]);
 MK Third=mmk(mid,wm(from(ker[2][0]),wt));
 {MK V(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int a=i*n+j,b=j*n+i;setj(V,b,size({Mp(Third.p,a),Mp(Third.k,a)},I(65536)));}Third=std::move(V);}
'''+s[a:]
s=s.replace('  K result{},curve{};', '  vector<K> result(n),curve(n);')
s=s.replace('result=add(result,prod(z,D[q][k].p));curve=add(curve,prod(z,D[q][k].s));','result[j]=add(result[j],prod(z,D[q][k].p));curve[j]=add(curve[j],prod(z,D[q][k].s));')
a=s.index('  cout<<i<<')
s=s[:a]+r'''
  for(int a=0;a<n;a++){
   K zr{},sr{};
   for(int j=0;j<n;j++){
    int t=j*n+a;K g{Mp(Third.p,t),Mp(Third.k,t)};
    zr=add(zr,prod(result[j],g));sr=add(sr,prod(curve[j],g));
   }
   cout<<i<<","<<a<<","<<zr.a.a<<","<<zr.a.b<<","<<zr.b.a<<","<<zr.b.b<<","<<sr.a.a<<","<<sr.a.b<<","<<sr.b.a<<","<<sr.b.b<<"\n";
  }
 }
 cerr<<"center "<<off+4<<" ; raw divisor 256^13\n";
}
'''
Path('native48_orbit_shell_sixth_interface85_det.cpp').write_text(s)
