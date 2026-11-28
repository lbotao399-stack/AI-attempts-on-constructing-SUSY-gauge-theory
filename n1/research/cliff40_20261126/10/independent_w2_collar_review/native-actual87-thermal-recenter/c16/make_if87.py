from pathlib import Path
for half in ('near','det'):
 p=Path(f'native48_orbit_shell_sixth_interface86_{half}.cpp')
 s=p.read_text().replace('argc==5','argc==6').replace('ifstream rf(argv[4]);vector<K> rank(25);','ifstream rf(argv[4]),rg(argv[5]);vector<K> rank(25),rank2(25);').replace('auto rb0=[&](I u){','for(auto &z:rank2){z.a=read(rg);z.b=read(rg);}\n  auto rb0=[&](I u,vector<K> const& rank){').replace('rb0(u[i])','rb0(u[i],rank)')
 if half=='near':
  s=s.replace('  if(j==21){','  if(j==30){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==21){').replace('z.local.push_back(q);','if(j==30)q.z=prod(q.z,rb0(u[i],rank2));z.local.push_back(q);')
 else:
  s=s.replace('  if(j==8){auto','  if(j==8){auto a=array<int,4>{3,0,0,1};assert(std::count(A.begin(),A.end(),a)==1);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==8){auto').replace('if(j==8)x.p=prod(x.p,rb0(u[i],rank));','if(j==8)x.p=prod(x.p,prod(rb0(u[i],rank),rb0(u[i],rank2)));')
 Path(f'native48_orbit_shell_sixth_interface87_{half}.cpp').write_text(s)
