from pathlib import Path
for half in ('near','det'):
 s=Path(f'native48_orbit_shell_sixth_interface87_{half}.cpp').read_text().replace('argc==6','argc==7')
 s=s.replace('rf(argv[4]),rg(argv[5]);vector<K> rank(25),rank2(25);','rf(argv[4]),rg(argv[5]),rh(argv[6]);vector<K> rank(25),rank2(25),rank3(25);').replace('  auto rb0=[&]','  for(auto &z:rank3){z.a=read(rh);z.b=read(rh);}\n  auto rb0=[&]')
 if half=='near':
  s=s.replace('  if(j==44){','  if(j==23){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==44){')
  s=s.replace('z.local.push_back(q);','if(j==23)q.z=prod(q.z,rb0(u[i],rank3));z.local.push_back(q);')
 else:
  s=s.replace('  if(j==8){auto','  if(j==7){auto a=array<int,4>{3,0,0,1};assert(std::count(A.begin(),A.end(),a)==1);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==8){auto',1)
  s=s.replace('D[j][i]=x;','if(j==7)x.p=prod(x.p,rb0(u[i],rank3));D[j][i]=x;')
 Path(f'native48_orbit_shell_sixth_interface88_{half}.cpp').write_text(s)
