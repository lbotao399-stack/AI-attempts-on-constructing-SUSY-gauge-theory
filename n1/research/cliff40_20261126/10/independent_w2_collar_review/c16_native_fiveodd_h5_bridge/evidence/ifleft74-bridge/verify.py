from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import prod,factorial as f
fac=f
import csv,json
root=Path('ifleft74-bridge')
res=Path('ifleft74/verify.py').read_text()
exec(res[res.index('text='):res.index('def rd')])
exec(res[res.index('def pr('):res.index('A,B=rd')])
b=lambda l:Q(2*l+1,prod(range(1,2*l+2,2))**3)
# Using positivity, actual arm modal ratio <= p_l^3. Physical k score of
# its l coefficient is <=42+3l. After first omitted mode, double first.
assert sum(b(l) for l in range(1,7))+2*b(7)<Q('.12')
assert 2*b(7)<Q('4e-18') and 2*b(7)*(42+21)<Q('3e-16')
primitive_jet_tail=max(Q(1,f(25))/(1-Q(1,26)),Q(26,f(25))/(1-Q(1,26)))
assert primitive_jet_tail<Q('2e-24')
assert (Q(1,2**13*f(13)*prod(range(3,28,2))))<Q('1e-26')
# F exp and two omitted high-mode endpoints: include generous raw Z-relative pad
# after positive law source score<=5, raw ss<=30 and thermal absolute<=500.
vT=Q('1e-16');kT=Q('1e-14')
assert (vT*(500*30+250)+kT*30)*2<Q('1e-9')
def rr(n,prefix='raw'):
 J={}
 for row in csv.reader(open(root/f'{prefix}{n}.csv')):
  h=row[0];r=list(map(Q,row[1:]));u=(r[1]+r[0])/2
  uq=min((Q(-1),Q(0),Q(1,2),Q(1)),key=lambda p:abs(u-p))
  assert h in [('network_'+x) for x in ('parallel','reverse')]+[('patch_'+x) for x in ('parallel','reverse')]
  assert r[0]<=uq<=r[1] and (h,uq) not in J
  d=Q('1e-9')*r[2];J[h,uq]=[pad(tuple(r[i:i+2]),d) for i in range(2,14,2)]
 assert len(J)==16;return J
A,B,C,D=rr(125),rr(131),rr(125,'gaunt'),rr(131,'gaunt');assert set(A)==set(B)==set(C)==set(D)
J={}
for h in A:
 assert all(max(v[0] for v in xs)<=min(v[1] for v in xs) for xs in zip(A[h],B[h],C[h],D[h]))
 J[h]=pr(A[h])
for tag in ('network_reverse','network_parallel','patch_reverse','patch_parallel'):
 h,q=J[tag,1],J[tag,-1]
 for k in h:
  z=q[k] if k not in ('log_s','log_ks') else (-q[k][1],-q[k][0])
  assert max(z[0],h[k][0])<=min(z[1],h[k][1])
# Relative p2 direction alters actual final mixed response at same radial values.
reversal=sub(J['patch_reverse',1]['log_kss'],J['patch_parallel',1]['log_kss'])
r1=sub(J['network_reverse',1]['log_s'],J['network_parallel',1]['log_s'])
r2=sub(J['network_reverse',1]['log_ks'],J['network_parallel',1]['log_ks'])
assert r1[0]>Q('3.59e-5') and r2[0]>Q('6.9e-5')
assert J['network_parallel',1]['log_s'][1]<0<J['network_reverse',1]['log_s'][0]
assert reversal[0]<0<reversal[1]
slots=[sum(abs(l-j)<=d<=l+j and (l+j+d)%2==0 for l in range(7) for j in range(7)) for d in range(3)]
assert slots==[7,12,16]
obs={str(h):conv(j) for h,j in J.items()}
pack=dict(scope='original restricted left 5 odds + actual h5 mediator, 69 left odds + outside pinned, four original pins, accepted collinear p1/p2 axes',all_six_raw_intervals_overlap=True,net_scopes=16,exact_gaunt_slot_counts=slots,angular_and_gaunt_all_overlap=True,orientation_reversal_network_odds={'log_s':list(map(float,r1)),'log_ks':list(map(float,r2))},orientation_reversal_full_log_kss=list(map(float,reversal)),result=obs,sha={p:sha256(Path(p).read_bytes()).hexdigest() for p in ['ifleft74-bridge/run.cpp','ifleft74-bridge/geometry.json','ifleft74-bridge/raw125.csv','ifleft74-bridge/raw131.csv','ifleft74-bridge/gaunt125.csv','ifleft74-bridge/gaunt131.csv']})
(root/'verified.json').write_text(json.dumps(pack,indent=2)+'\n')
print(pack['orientation_reversal_full_log_kss'])
for h in ('network_reverse','network_parallel','patch_reverse','patch_parallel'):
 print(h,obs[str((h,Q(1)))])
