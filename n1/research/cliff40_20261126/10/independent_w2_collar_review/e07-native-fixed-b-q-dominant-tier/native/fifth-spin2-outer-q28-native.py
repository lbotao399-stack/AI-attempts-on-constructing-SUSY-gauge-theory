"""Original native conditional w deck on one exact predeclared outer q cubature node."""
import os,json
from pathlib import Path
from hashlib import sha256
P=Path('fifth-spin2-outer-q28.json')
assert sha256(P.read_bytes()).hexdigest()=='80420acf16276574bf2e1cb99d625bd16876dd32709eb3b486af62cd0581fdff'
QIDX=int(os.environ['Q28_INDEX']);assert 0<=QIDX<7
Q_EXACT=json.loads(P.read_text())['groups'][3]['rows'][QIDX]['q_exact']
p=Path('fifth-spin2-unit-k0.py')
assert sha256(p.read_bytes()).hexdigest()=='a0da96bb289c9f3d23f9faa563f166a1fcd95f9be9b700217ccb4fdd848d7c33'
s=p.read_text().replace('a.last<=896','a.last<=112').replace('NATIVE_K0_DIRECTED_SHARD','NATIVE_ACTUAL_CONDITIONAL_W_RAW_Q')
i=s.index('for iq,js,');j=s.index(' T=basis24',i)
s=s[:i]+'''pp=Path('fifth-spin2-high95-positive-receiver.json')
assert sha256(pp.read_bytes()).hexdigest()=='fa905ae179070bb523e6ba9470de993a8f8f4041a4a8bc5df76128fe113fc1a9'
disk_nodes=json.loads(pp.read_text())['disk_nodes']
Q_REAL=list(map(ri,Q_EXACT))
b0,b2=ivf(F(609,641)),ivf(F(200,641))
ee_q=[z/iv.sqrt(1-Q_REAL[0]**2)for z in Q_REAL[1:]]
for ni,it in product(range(16),range(7)):
 id=len(pool)
 if id<a.first or id>=a.last:
  pool.append(None);continue
 q=Q_REAL;qs=q[0]
 s=prod([b0,I(0),-b2,I(0)],q)
 ws,vy=map(lambda q:ivf(F(q)),disk_nodes[ni])
 phi=2*iv.pi*it/7; b=iv.sqrt(1-ws*ws-vy*vy)
 w0=[ws,b*iv.cos(phi),vy,b*iv.sin(phi)]
 ee=ee_q
 ff=[z/iv.sqrt(1-s[0]*s[0])for z in s[1:]]
 gg=[z/iv.sqrt(1-ws*ws)for z in w0[1:]]
 UZ=prod(prod([qs]+[-z for z in q[1:]],w0),s);Uv=UZ[1:]
 assert (UZ[0]-b0*ws-b2*vy).a<=0<=(UZ[0]-b0*ws-b2*vy).b
'''+s[j:]
s=s.replace('qwt*swt*wwt*wg[iu]*wg[ivv]/7*','1*').replace('e0=[I(1),I(0),I(0)];s0=','e0=ee_q;s0=')
s=s.replace('rad=ivD(g[\'q\'][1])','rad=ivD(iv.sqrt(1-g[\'q\'][0]**2))')
s=s.replace('if a.control and i in (0,13,35) and j in (0,9,25):','if a.control and g["id"] in (0,27,59,111) and i in (0,13,35) and j in (0,9,25):')
exec(compile(s,str(p),'exec'),globals())
