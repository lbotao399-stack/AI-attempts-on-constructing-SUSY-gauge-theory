from decimal import Decimal as D
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import json,numpy as np
a,b=[np.load(f'e07_qgroup_common_2_{i}.npz')for i in (0,10)]
assert [(int(z['lo']),int(z['hi'])) for z in (a,b)]==[(0,10),(10,21)]
assert sum(int(z['n'])for z in (a,b))==199584
assert 'exactly zero on both' in Path('e07_qgroup_transverse_reflection.txt').read_text()
def d(x):return D(str(float(x)))
fld=lambda k:a[k]+b[k]
x,uc,ud=map(D,['.0243','1.50','1.92']);k=uc*ud*x*x
P=D(16).sqrt()*uc/(1-k);Q=D(8).sqrt()*ud/(1-k);r=uc*ud*x/(1-k);R=D(16).sqrt()*r
caps=[P*Q+D(120).sqrt()*r**2,P*R,Q*R,3*D(120).sqrt()*(uc/(1-k))**2,3*D(28).sqrt()*(ud/(1-k))**2]
arch=np.load('e07_nine_shared_2.npz')['M']
assert max(np.linalg.norm(arch,ord=1),np.linalg.norm(arch,ord=np.inf))<2
iv=[];centers=[]
for i in range(4):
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
 wr=d(fld('qtvs')[i])*D('1.01e-9')+D('1e-22')
 center=d(fld('base')[i])+d(fld('correction')[i].real); rad=m1+m2+m3+wr
 quo=(F(center-rad),F(center+rad))
 if i>=2:
  assert quo[0]<=0<=quo[1]
  quo=(F(0),F(0))
 centers.append(F(center));iv.append(quo)
 print('exact scope t2 original nine-link shared component',i,'center',center,'outward',list(map(float,quo)),'TV',d(fld('qtvs')[i]),'separate errors',m1,m2,m3,wr)
payload=json.loads(Path('e07_qgroup_ordered_coeff.json').read_text())
pairs=[(e,[list(map(F,t))for t in c])for e,c in payload['spectators']]
assert len(pairs)==18
probe=[c for e,c in pairs if e==[[5,0,0,0],1]][0][0]
da=sum(a*b for a,b in zip(probe,centers))
assert abs(da-F('-1.129004272266435e-14'))<F('3e-15')
def sqrtupper(z):
 g=10**48; t=z*g*g; n=-(-t.numerator//t.denominator); s=isqrt(n)
 return F(s+(s*s<n),g)
def check(ch):
 return sum(sqrtupper(sum(sum(w*v for w,v in zip(vec,ch))**2 for vec in mat))for _,mat in pairs)
vert=[check(w)for w in product(*iv[:2],(F(0),),(F(0),))]
lim=max(vert)
bare=F('.95883449172879')*lim
# Full group is sum over all allowed e-wise unit physical tangent directions.
assert bare<F('1e-10')
print('strict complete actual q group directional raw cap: true B normalized',float(lim),'original absolute bare',float(bare),'2D exact corners',list(map(float,vert)))
print('true qgroup common moment covariance not assumed: same corner across all 18 real spectators; article no delta Q or delta denominator')
print('specific earlier exact Wilson probe nominal recovered',float(da),'old derivative9 agree')
res=[]
for name,mu in payload['common_moment_schema']:
 if name=='q' or mu>=2:
  res.append(dict(link=name,component=mu,status=('exact-zero-reflection' if mu>=2 else 'verified-full-nine'),true_relative_B_interval=(['0','0'] if mu>=2 else [str(v)for v in iv[mu]]),narrow_Z_B_upper='.95883449172879'))
 else:
  res.append(dict(link=name,component=mu,status='not-computed-full-nine'))
Path('e07_wilson_common_36_manifest.json').write_text(json.dumps(dict(exterior='t2 native m0 beta8',what='fixed-Q original Wilson source derivatives, no other derivatives',moments=res,full_q_group_original_abs_cap=str(bare),spatial_source_node_rule='e07_spatial_pr_degree6.json'),indent=2))
