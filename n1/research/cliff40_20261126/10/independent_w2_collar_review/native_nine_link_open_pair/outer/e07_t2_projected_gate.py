from decimal import Decimal as D
from pathlib import Path
import numpy as np
def d(x):return D(str(float(x)))
a=np.load('e07_t2_projected_pair.npz'); o=np.load('e07_nine_shared_2.npz')
assert int(a['n'])==84240 and int(a['row'])==8
f,o_t=[Path(x).read_text() for x in ('e07_t2_projected_pair.txt','e07_nine_shared_2.txt')]
find=lambda txt: next(z for z in txt.splitlines() if 'proposed nodes' in z)
assert find(f)==find(o_t)
for label in ('3 radial nodes and positive mass','native low marked bin 2 normalized positive repair coefficient','raw I moments'):
 assert next(z for z in f.splitlines() if label in z)==next(z for z in o_t.splitlines() if label in z)
assert f.count('actual mixed-geometry bounded row')==9
ow=D('4.1873e-5')
assert .00003 < float(a['coverage']) < float(ow)*1.60
m=a["K1"]; m=(m-m.T)/2
u,s,v=np.linalg.svd(m,full_matrices=False)
mm=lambda A,B:np.einsum('ij,jk->ik',A,B,optimize=False)
e=np.linalg.norm(mm(u*s,v)-m);du=np.linalg.norm(mm(u.conj().T,u)-np.eye(72));dv=np.linalg.norm(mm(v,v.conj().T)-np.eye(72))
assert max(du,dv)<1e-9 and e<1e-20
nuc=d(s.sum())*(1+d(du)+D('1e-10'))*(1+d(dv)+D('1e-10'))+D(72).sqrt()*d(e)+D('1e-25')
old_first=d(o['totals'][0])-d(o['totals'][4]); new_first=d(a['correction'].real)
assert abs(old_first-new_first)<D('1e-23')
n0=d(o['totals'][0])
first_M=D('.036972')*(nuc+d(a['ferr'])+D('2e-10')*d(a['fref']))+abs(old_first-new_first)
x,uc,ud=map(D,['.0243','1.50','1.92']);k=uc*ud*x*x
P=D(16).sqrt()*uc/(1-k); Q=D(8).sqrt()*ud/(1-k); rr=uc*ud*x/(1-k)
R=D(16).sqrt()*rr
# Pure blocks use conservative 3 times pair antisymmetry bound on the Gram; mixed uses exact wedge properties.
cap=[P*Q+D(120).sqrt()*rr**2,P*R,Q*R,3*D(120).sqrt()*(uc/(1-k))**2,3*D(28).sqrt()*(ud/(1-k))**2]
bound=[k*(d(b)+d(e))*D('1.000001') for k,b,e in zip(cap,a['abs'],a['err'])]
higher=sum(map(d,a['higher']))*D('1.000001')
r=D('1.73e-14')+D('8.21e-17')+first_M+sum(bound)+higher
dc=D('.0023259116334591688'); dr=D('.0000035095941741')
assert dc>dr
lo,hi=n0-r,n0+r
rr=sorted([x/y for x in [lo,hi] for y in [dc-dr,dc+dr]])
print('same t2 complete row and q roster',int(a['n']), 'source weight abs',d(a['coverage']))
print('genuine first-M old and new centers',old_first,new_first,'nuclear',nuc,'actual common nuclear input err',d(a['ferr']),'first-M pad',first_M)
print('actual true mixed and pure block radii',bound,'sum',sum(bound),'actual conditioned higher V=2.02',higher, 'individual',a['higher'])
print('raw with uncut D',lo,hi,'same t2 finite frozen original AP nine-link ratio',rr[0],rr[-1],'strict sign',('POS' if min(rr)>0 else 'NEG' if max(rr)<0 else 'UNRESOLVED'))
