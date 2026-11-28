from pathlib import Path
p=Path('native48_orbit_shell_sixth_near.cpp');s=p.read_text()
s=s.replace('ifstream f(argv[1]);int S,C;',r'''assert(argc==4);int mask=atoi(argv[3]);assert(mask>=0&&mask<=3);
 ifstream f(argv[1]);int S,C;''')
s=s.replace('int offset=0;',r'''int offset=0;
 auto radial=[&](int id,I ui,I ri){
  K rr;
  for(int j=0;j<n;j++){
   K q=ej({3,0,0},u[j],I(0),false).p;
   if(id==23)q=prod(q,prod(fx(3,0,0,1,u[j],r[j]).z,fx(5,0,0,-1,u[j],r[j]).z));
   else {assert(id==15);auto f3=fx(3,0,0,1,u[j],r[j]).z;auto f7=fx(7,0,0,1,u[j],r[j]).z;q=prod(q,prod(f3,prod(f7,prod(f7,f7))));}
   auto h6=kern(6,0,ui,u[j],ri,r[j]);
   rr=add(rr,size(prod(q,h6),I(256)*w[j])); // revert arithmetic kernel divisor; actual new edge unscaled.
  }
  return rr;
 };''')
s=s.replace('vector<array<int,4>> A(t);for(auto& p:A)for(int& h:p)f>>h;',r'''vector<array<int,4>> A(t);for(auto& p:A)for(int& h:p)f>>h;
  bool change=(j==23&&(mask&1))||(j==15&&(mask&2));
  if(change){assert(d==0&&e==0&&std::count(A.begin(),A.end(),array<int,4>{7,0,0,1})==3);A.erase(std::find(A.begin(),A.end(),array<int,4>{7,0,0,1}));}''')
s=s.replace('z.local.push_back(q);','if(change)q.z=prod(q.z,radial(j,u[i],r[i]));z.local.push_back(q);')
Path('native48_orbit_shell_sixth_near_interface82.cpp').write_text(s)
