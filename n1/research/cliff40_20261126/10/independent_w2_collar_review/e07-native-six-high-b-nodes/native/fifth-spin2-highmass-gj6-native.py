"""Original native conditional w deck on one exact predeclared outer q cubature node."""
import os,json
from pathlib import Path
from hashlib import sha256
P=Path('fifth-spin2-highmass-gj6-q28.json')
assert sha256(P.read_bytes()).hexdigest()=='cbaeb399c662781f509d6e4bc2e7f2e9cc3ad53bed74bcd60cc1ce4d76f0085a'
QIDX=int(os.environ['Q28_INDEX']);QTIER=int(os.environ['Q28_TIER']);assert 0<=QIDX<7 and 0<=QTIER<4
Q_EXACT=json.loads(P.read_text())['groups'][QTIER]['rows'][QIDX]['q_exact']
p=Path('fifth-spin2-unit-k0.py')
assert sha256(p.read_bytes()).hexdigest()=='a0da96bb289c9f3d23f9faa563f166a1fcd95f9be9b700217ccb4fdd848d7c33'
s=p.read_text().replace('a.last<=896','a.last<=42').replace('NATIVE_K0_DIRECTED_SHARD','NATIVE_ACTUAL_HIGHMASS_GJ6_42_W_RAW_Q')
i=s.index('for iq,js,');j=s.index(' T=basis24',i)
s=s[:i]+'''pp=Path('fifth-spin2-highmass-gj6-cert.json')
assert sha256(pp.read_bytes()).hexdigest()=='1fa5b057c91bf2f92e2197356ab8b0996bd9516557fe9975a374d883ddd95d21'
disk_nodes=[(z['q0_interval'],z['q_axis_interval'])for z in json.loads(pp.read_text())['nodes']]
Q_REAL=list(map(ri,Q_EXACT))
b0,b2=ivf(F('1509969389767258864176592627040018948291075697962677086999/1628581477926081517741302084563814259760102024269340169449')),ivf(F('610139387525335741251612529536045081134393439249246453760/1628581477926081517741302084563814259760102024269340169449'))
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
