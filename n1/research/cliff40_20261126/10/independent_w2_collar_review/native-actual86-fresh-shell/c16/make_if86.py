from pathlib import Path
bern=r'''
  ifstream rf(argv[ARG]);vector<K> rank(25);
  for(auto &z:rank){z.a=read(rf);z.b=read(rf);}
  auto rb0=[&](I u){
   I x=(I(1)+u)/I(2),y=(I(1)-u)/I(2),a[25],b[25],cf(1);a[0]=b[0]=I(1);
   for(int j=1;j<=24;j++){a[j]=a[j-1]*x;b[j]=b[j-1]*y;}
   K w;for(int j=0;j<=24;j++){w=add(w,size(rank[j],cf*a[j]*b[24-j]));if(j<24)cf=cf*I(24-j)/I(j+1);}return w;
  };
'''
s=Path('native48_orbit_shell_sixth_interface85_near.cpp').read_text().replace('assert(argc==4);','assert(argc==5);')
s=s.replace(' int offset=0;',bern.replace('ARG','4')+'\n int offset=0;')
s=s.replace('  if(j==21){','  if(j==44){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==3);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==21){')
s=s.replace('z.local.push_back(q);','if(j==44)q.z=prod(q.z,rb0(u[i]));z.local.push_back(q);')
Path('native48_orbit_shell_sixth_interface86_near.cpp').write_text(s)
s=Path('native48_orbit_shell_sixth_interface85_det.cpp').read_text()
s=s.replace(' int off=0,m0=-1;',bern.replace('ARG','4')+'\n int off=0,m0=-1;')
s=s.replace('  if(j==6){','  if(j==8){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==3);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==6){')
s=s.replace('D[j][i]=x;','if(j==8)x.p=prod(x.p,rb0(u[i]));D[j][i]=x;')
Path('native48_orbit_shell_sixth_interface86_det.cpp').write_text(s)
s=Path('native48_orbit_shell_sixth_near_tail.cpp').read_text().replace('j<(p==0?3:5)','j<3')
Path('native48_orbit_shell_sixth_interface86_shell.cpp').write_text(s)
for n in (125,131):
 q=Path(f'native48_orbit_shell_sixth_remainder_input_{n}.txt').read_text().splitlines()
 assert len(q)==n+11
 Path(f'if86-shell-{n}.txt').write_text('\n'.join(q[:n+1]+q[n+3:n+6]+q[n+8:])+'\n')
