"""Actual fixed q/s conditional 112-row original native E07 cofactor tape."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-unit-k0.py')
assert sha256(p.read_bytes()).hexdigest()=='a0da96bb289c9f3d23f9faa563f166a1fcd95f9be9b700217ccb4fdd848d7c33'
s=p.read_text().replace('a.last<=896','a.last<=112').replace('NATIVE_K0_DIRECTED_SHARD','NATIVE_ACTUAL_CONDITIONAL_W_RAW_Q')
i=s.index('for iq,js,');j=s.index(' T=basis24',i)
s=s[:i]+'''pp=Path('fifth-spin2-conditional-w-positive-receiver.json')
assert sha256(pp.read_bytes()).hexdigest()=='45273c66e6fc578a2740b36cacc3df9634bfb0338a375c01ba6d1d18cad5af04'
disk_nodes=json.loads(pp.read_text())['disk_nodes']
for ni,it in product(range(16),range(7)):
 id=len(pool)
 if id<a.first or id>=a.last:
  pool.append(None);continue
 q=list(map(lambda q:ivf(F(q)),['3/5','4/5','0','0']));qs=q[0]
 s=list(map(lambda q:ivf(F(q)),['12/25','16/25','9/25','-12/25']))
 ws,vy=map(lambda q:ivf(F(q)),disk_nodes[ni])
 phi=2*iv.pi*it/7; b=iv.sqrt(1-ws*ws-vy*vy)
 w0=[ws,b*iv.cos(phi),-vy,b*iv.sin(phi)]
 ee=[I(1),I(0),I(0)]
 ff=[z/iv.sqrt(1-s[0]*s[0])for z in s[1:]]
 gg=[z/iv.sqrt(1-ws*ws)for z in w0[1:]]
 UZ=prod(prod([qs]+[-z for z in q[1:]],w0),s);Uv=UZ[1:]
 assert (UZ[0]-ivf(F(4,5))*ws-ivf(F(3,5))*vy).a<=0<=(UZ[0]-ivf(F(4,5))*ws-ivf(F(3,5))*vy).b
'''+s[j:]
s=s.replace('qwt*swt*wwt*wg[iu]*wg[ivv]/7*','1*')
s=s.replace('if a.control and i in (0,13,35) and j in (0,9,25):','if a.control and g["id"] in (0,27,59,111) and i in (0,13,35) and j in (0,9,25):')
exec(compile(s,str(p),'exec'),globals())
