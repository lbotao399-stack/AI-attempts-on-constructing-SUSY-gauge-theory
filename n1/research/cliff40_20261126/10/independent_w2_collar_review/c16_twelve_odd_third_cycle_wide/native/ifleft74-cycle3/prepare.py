from pathlib import Path
P=Path('ifleft74-cycle3')
s=Path('ifleft74-loop3/radial.cpp').read_text()
s=s.replace('assert(argc==2);ifstream ff(argv[1]);','assert(argc==2 || argc==4); I u2=argc==4?I(atoi(argv[2]))/I(atoi(argv[3])):I(-3)/I(5), r2=root(I(1)-sq(u2));ifstream ff(argv[1]);')
s=s.replace('vector<K> dweight(n),nw(n);','''vector<K> dweight(n),nw(n),fv(n),gv(n),tv(n),fc(n),gc(n);
 vector<K> HH(size_t(n)*n);
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
  K b=size(kern(6,0,u[i],u[j],r[i],r[j]),I(256));
  HH[i*n+j]=HH[j*n+i]=b;
 }
 for(int i=0;i<n;i++){
  auto b=f7(u[i]);auto z=prod(b,b);
  auto fx=size(kern(6,0,u2,u[i],r2,r[i]),I(256));
  fc[i]=prod(fx,size(prod(ex0(4,u[i]),z),w[i]));
  gv[i]=size(prod(ex0(2,u[i]),prod(z,z)),w[i]);
  tv[i]=size(prod(ex0(3,u[i]),prod(z,b)),w[i]);
 }
 for(int i=0;i<n;i++){
  K g{};for(int j=0;j<n;j++)g=add(g,prod(HH[i*n+j],fc[j]));
  gc[i]=prod(g,gv[i]);
 }
 for(int i=0;i<n;i++){
  K h{};for(int j=0;j<n;j++)h=add(h,prod(HH[i*n+j],gc[j]));
  dweight[i]=prod(h,tv[i]);
 }
 auto out_=[](K q){cout<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b<<"\\n";};
 cout<<setprecision(22);
 for(int sg:{-1,1}){
  I ut=I(3*sg)/I(5);K y{};
  for(int j=0;j<n;j++)y=add(y,prod(gc[j],size(kern(6,0,ut,u[j],I(4)/I(5),r[j]),I(256))));
  auto ff7=f7(ut);auto old=prod(prod(ff7,ff7),prod(ff7,ff7));
  cout<<"attach,"<<sg;out_(prod(y,prod(prod(ff7,ff7),ff7)));
  cout<<"prevt,"<<sg;out_(old);
 }''')
s=s.replace('for(int i=0;i<n;i++){\n  K f=f7(u[i]);K db=prod(prod(f,f),prod(f,f));\n  dweight[i]=size(prod(ex0(3,u[i]),db),w[i]);\n }','')
(P/'radial.cpp').write_text(s)
s=Path('ifleft74-p1radial/forward.cpp').read_text().replace('fpow(scaleF(7,u2),2)','scaleF(7,u2)')
(P/'join.cpp').write_text(s)
