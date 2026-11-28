from pathlib import Path
for half in ('near','det'):
 s=Path(f'native48_orbit_shell_sixth_interface88_{half}.cpp').read_text()
 if half=='near':
  s=s.replace('argc==7','argc==9')
  s=s.replace('rh(argv[6]);vector<K> rank(25),rank2(25),rank3(25);','rh(argv[6]),ri(argv[7]),rj(argv[8]);vector<K> rank(25),rank2(25),rank3(25),rankx(25),rankxp(25);')
  s=s.replace('  auto rb0=[&]','  for(auto &z:rankx){z.a=read(ri);z.b=read(ri);}\n  for(auto &z:rankxp){z.a=read(rj);z.b=read(rj);}\n  auto rb0=[&]')
  s=s.replace('  if(j==30){','  if(j==44){auto a=array<int,4>{7,0,0,1};assert(std::count(A.begin(),A.end(),a)==2);A.erase(std::find(A.begin(),A.end(),a));}\n  if(j==30){')
  s=s.replace('z.local.push_back(q);','if(j==44)q.z=prod(q.z,rb0(u[i],rankxp));z.local.push_back(q);')
  s=s.replace('auto contact=yf(M[a0*n+j],prod(Tail[j].z,cut));','auto contact=yf(M[a0*n+j],prod(prod(Tail[j].z,cut),rb0(u[j],rankx)));')
 else:
  s=s.replace('rh(argv[6]);vector<K> rank(25),rank2(25),rank3(25);','rh(argv[6]),ri(argv[7]);vector<K> rank(25),rank2(25),rank3(25),rankz(49);')
  s=s.replace('  auto rb0=[&]','  for(auto &z:rankz){z.a=read(ri);z.b=read(ri);}\n  auto rb0=[&]')
  a=s.index('  auto rb0=[&]');b=s.index(' int off=0',a)
  rs=s[a:b].replace('rb0','rbZ').replace('[25]','[49]').replace('24','48')
  s=s[:b]+rs+s[b:]
  s=s.replace('MK Old=hinge(0),New=hinge(1);','MK Old=hinge(0);')
  s=s.replace(' auto S=mmk(wc(New,pd(0)),Stem); // boundary x -> shared z -> clean c.',r''' vector<K>S(n),zd=pd(0);
 for(int j=0;j<n;j++)for(int i=0;i<n;i++){
  int k=i*n+j;K r=prod(zd[i],rbZ(u[i],rankz));
  S[j]=add(S[j],prod(r,{Mp(Stem.p,k),Mp(Stem.k,k)}));
 }
''')
  s=s.replace('wp[j]=prod(size(D[v[2][1]][j].p,w[j]),{Mp(S.p,k),Mp(S.k,k)});','wp[j]=prod(size(D[v[2][1]][j].p,w[j]),S[j]);')
 Path(f'native48_orbit_shell_sixth_interface89_{half}.cpp').write_text(s)
