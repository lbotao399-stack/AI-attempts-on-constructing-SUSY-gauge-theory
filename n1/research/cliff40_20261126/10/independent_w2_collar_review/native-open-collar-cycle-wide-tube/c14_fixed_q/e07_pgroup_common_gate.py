from decimal import Decimal as D
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import json,numpy as np
from hashlib import sha256
pins={
 'e07_nine_shared_2.npz':'72ecdabb120e4c5e661763c87b61423853cca709974fc418ccb38ee688ac5b4a',
 'e07_spatial_pr_degree6.json':'9822d8d0e20109ad594834f737538d03d97126bfc5ee521e0a056ff548654722',
 'e07_odd_q21_rules.json':'62de6cd5d28592959830fba6c84452f00e93fc0cbd3ba2559c137ad7f6eb69df',
 'e07_pgroup_ordered_coeff.json':'c50a5f0be1a5724ab09db62bfa6d37ca2fa2325fdced07163321f3251d674978',
}
assert all(sha256(Path(f).read_bytes()).hexdigest()==h for f,h in pins.items())
a,b=[np.load(f'e07_pgroup_common_2_{i}.npz')for i in (0,4)]
assert [(int(z['lo']),int(z['hi'])) for z in (a,b)]==[(0,4),(4,9)]
assert sum(int(z['n'])for z in (a,b))==184860
assert 'exactly zero on both' in Path('e07_qgroup_transverse_reflection.txt').read_text()
def d(x):return D(str(float(x)))
fld=lambda k:a[k]+b[k]
x,uc,ud=map(D,['.0243','1.50','1.92']);k=uc*ud*x*x
P=D(16).sqrt()*uc/(1-k);Q=D(8).sqrt()*ud/(1-k);r=uc*ud*x/(1-k);R=D(16).sqrt()*r
caps=[P*Q+D(120).sqrt()*r**2,P*R,Q*R,3*D(120).sqrt()*(uc/(1-k))**2,3*D(28).sqrt()*(ud/(1-k))**2]
arch=np.load('e07_nine_shared_2.npz')['M']
assert max(np.linalg.norm(arch,ord=1),np.linalg.norm(arch,ord=np.inf))<2
# New p weights are propagated to raw arithmetic too. Exact second moments give
# E|p_1| <= sqrt((1-E p0^2)/3) < .143 under the native radial tilt and
# exactly to the fractional-moment precision by the finite Radau rule.
g6=json.loads(Path('e07_spatial_pr_degree6.json').read_text())
p02=sum(F(w)*F(x)**2 for x,w in zip(g6['x'],g6['w']))
assert (1-p02)/3<F('.143')**2
raw_p_abs=[D(1),D('.143')]
iv=[];centers=[]
for i in range(2):
 m=fld('K1')[i];m=(m-m.T)/2
 u,s,v=np.linalg.svd(m,full_matrices=False)
 mm=lambda A,B:np.einsum('ij,jk->ik',A,B,optimize=False)
 e=np.linalg.norm(mm(u*s,v)-m);t=np.linalg.norm(mm(u.conj().T,u)-np.eye(72));w=np.linalg.norm(mm(v,v.conj().T)-np.eye(72))
 assert max(t,w)<1e-9 and e<1e-20
 nuc=d(s.sum())*(1+d(t)+D('1e-10'))*(1+d(w)+D('1e-10'))+D(72).sqrt()*d(e)+D('1e-25')
 ke=d(fld('ferr')[i])+D('2e-10')*d(fld('fref')[i])
 m1=D('.036972')*(nuc+ke)+2*ke
 m2=sum(c*(d(t)+d(s))for c,t,s in zip(caps,fld('abs')[i],fld('err')[i]))*D('1.000001')
 m3=sum(map(d,fld('higher')[i]))*D('1.000001')
 wr=raw_p_abs[i]*d(fld('qtvs')[i])*D('1.01e-9')+D('1e-22')
 center=d(fld('base')[i])+d(fld('correction')[i].real); rad=m1+m2+m3+wr
 quo=(F(center-rad),F(center+rad))
 centers.append(F(center));iv.append(quo)
 print('exact scope t2 original nine-link shared component',i,'center',center,'outward',list(map(float,quo)),'TV',d(fld('qtvs')[i]),'separate errors',m1,m2,m3,wr)
iv.extend([(F(0),F(0))]*2)
payload=json.loads(Path('e07_pgroup_ordered_coeff.json').read_text())
pairs=[(e,[list(map(F,t))for t in c])for e,c in payload['spectators']]
assert len(pairs)==18
assert all(M[j][0]==0 for e,M in pairs for j in range(3))
assert all(sum(row[1]**2 for row in M)==64 for e,M in pairs)
def sqrtupper(z):
 g=10**48; t=z*g*g; n=-(-t.numerator//t.denominator); s=isqrt(n)
 return F(s+(s*s<n),g)
def check(ch):
 return sum(sqrtupper(sum(sum(w*v for w,v in zip(vec,ch))**2 for vec in mat))for _,mat in pairs)
vert=[check(w)for w in product(*iv)]
lim=max(vert)
# Coefficient specialization on this physical t2 source: sharp directional
# operator norm is 18 x 8 |p_1 moment|, not a bound contaminated by M0.
assert lim>=144*max(map(abs,iv[1])) and lim-144*max(map(abs,iv[1]))<F('1e-45')
bare=F('.95883449172879')*lim
print('complete p fixed-Q spatial Wilson group cap true relative B',float(lim),'original absolute bare',float(bare),'four common moment vertices',list(map(float,vert)))
qpayload=json.loads(Path('e07_qgroup_ordered_coeff.json').read_text())
ek=lambda e:(tuple(e[0]),e[1])
assert not({ek(e)for e,_ in pairs}&{ek(e)for e,_ in qpayload['spectators']})
q_bare=F(json.loads(Path('e07_wilson_common_36_manifest.json').read_text())['full_q_group_original_abs_cap'])
assert 0<q_bare<F('7.8130e-13')
print('complete p+q 11 fixed-Q Wilson factors cover 36 disjoint exterior supports, shared absolute-bare cap',float(bare+q_bare))
Path('e07_pgroup_result.json').write_text(json.dumps(dict(physical_p=payload['physical_p'],case='t2 beta8 m0',pins=pins,computed_components=[0,1],transverse='exact physical axis2/color-e1/spin reflection',native_active_rows=184860,moment_intervals=[[str(a),str(b)]for a,b in iv],absolute_bare_group_upper=str(bare),absolute_bare_p_q_upper=str(bare+q_bare)),indent=2))
