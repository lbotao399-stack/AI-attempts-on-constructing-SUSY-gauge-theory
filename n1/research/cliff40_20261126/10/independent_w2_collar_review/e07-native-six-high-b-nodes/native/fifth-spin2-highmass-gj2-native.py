"""Original native conditional w deck on one exact predeclared outer q cubature node."""
import os,json
from pathlib import Path
from hashlib import sha256
P=Path('fifth-spin2-highmass-gj2-q28.json')
assert sha256(P.read_bytes()).hexdigest()=='8cba56657fd0db4152a733806ce93507a5a71eb9fd0282dcae8b07a03f60c54a'
QIDX=int(os.environ['Q28_INDEX']);QTIER=int(os.environ['Q28_TIER']);assert 0<=QIDX<7 and 0<=QTIER<4
Q_EXACT=json.loads(P.read_text())['groups'][QTIER]['rows'][QIDX]['q_exact']
p=Path('fifth-spin2-unit-k0.py')
assert sha256(p.read_bytes()).hexdigest()=='a0da96bb289c9f3d23f9faa563f166a1fcd95f9be9b700217ccb4fdd848d7c33'
s=p.read_text().replace('a.last<=896','a.last<=42').replace('NATIVE_K0_DIRECTED_SHARD','NATIVE_ACTUAL_HIGHMASS_GJ2_42_W_RAW_Q')
i=s.index('for iq,js,');j=s.index(' T=basis24',i)
s=s[:i]+'''pp=Path('fifth-spin2-highmass-gj2-cert.json')
assert sha256(pp.read_bytes()).hexdigest()=='daba8a8ff2547568e034c69d5a6f6d921a72bcd15175104a4f6e556bda6f6f95'
disk_nodes=[(z['q0_interval'],z['q_axis_interval'])for z in json.loads(pp.read_text())['nodes']]
Q_REAL=list(map(ri,Q_EXACT))
b0,b2=ivf(F('1554882761638409977861646896369513213338696976159404988975/1583668106054930404056247815234319994712480746072612267473')),ivf(F('300573231834309946835534312164162578676945642581129166848/1583668106054930404056247815234319994712480746072612267473'))
ee_q=[z/iv.sqrt(1-Q_REAL[0]**2)for z in Q_REAL[1:]]
for ni,it in product(range(6),range(7)):
 id=len(pool)
 if id<a.first or id>=a.last:
  pool.append(None);continue
 q=Q_REAL;qs=q[0]
 s=prod([b0,I(0),-b2,I(0)],q)
 ws,vy=map(ri,disk_nodes[ni])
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
s=s.replace('if a.control and i in (0,13,35) and j in (0,9,25):','if a.control and g["id"] in (0,11,20,41) and i in (0,13,35) and j in (0,9,25):')
exec(compile(s,str(p),'exec'),globals())
