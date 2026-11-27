from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from hashlib import sha256
from math import isqrt
import json,numpy as np
d=Path(__file__).resolve().parent
def sh(x,k):return tuple((u+(j==k))%6 for j,u in enumerate(x))
sites=list(product(range(6),repeat=4))
ss=[(0,0,0)]+[tuple(t%6 if a==j else 0 for a in range(3)) for j in range(3) for t in (-1,1)]
star={((1,)+v,0) for v in ss}
sv={x for a,k in star for x in (a,sh(a,k))}
pp=[{(x,a),(x,b),(sh(x,a),b),(sh(x,b),a)} for x in sites for a,b in combinations(range(4),2)]
bad=set.union(*(x for x in pp if x&star))
prev={(tuple(x),j) for role in json.loads((d/'c15_forest_588_roles.json').read_text()) for x,j in role}
eset={y for x,j in prev for y in (x,sh(x,j))}
# All x1 intercell links on AP-seam time layers, disjoint; pick first 32 per time.
extra=sorted([(x,0) for x in sites if x[0] in (1,4) and (x,0) in bad-star]) 

assert len({y for x,j in extra for y in (x,sh(x,j))})==2*len(extra)
print('complete temporal all-time release',len(extra),flush=True)
assert all(not {x,sh(x,j)}&sv for x,j in extra)
assert len(prev|set(extra))==588+len(extra)
all_axis={(x,0) for x in sites if x[0] in (1,4)}
assert len(all_axis)==432
blocked=all_axis-(prev|set(extra))
assert len(extra)==18 and all(x[0]==1 for x,j in extra)
print('temporal true full class, star-incompatible, old within class',len(all_axis),len(blocked),len(all_axis&prev),flush=True)
assert all(not(p&star and p&prev) for p in pp)
n=len(extra); k=4*(14+2*n)
ans=[F(0)]*7
peredge=[ [F(0)]*7 for _ in extra ]
for name,pin,c in (
('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',2),
('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',1)):
 src=(d/name).read_bytes();assert sha256(src).hexdigest()==pin; src=src.decode()
 src=src.replace('inds=[ix[(t,)+x] for t in (1,2) for x in sites]','inds=[ix[(t,)+x] for t in (1,2) for x in sites]+[ix[x] for x,j in extra]+[ix[hop(x,j)] for x,j in extra]')
 src=src.replace('N,4,56',f'N,4,{k}').replace('error*72*8','error*72*69')
 oldline='X=Y-(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))).reshape(Y.shape)'
 assert oldline in src
 src=src.replace(oldline,'X=Y-np.einsum("ik,kj->ij",R.reshape(N*4,C*4),np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1)),optimize=False).reshape(Y.shape)\nassert np.isfinite(X).all()')
 src=src[:src.index('# Exact integer Gram trace bound')]
 with np.errstate(all='raise'):
  env={'extra':extra,'hop':sh};exec(compile(src,name,'exec'),env)
 E=env['mat_err']; S=env['scale']; I,g=env['I'],env['gam']
 U=env['XR'][env['inds']].reshape(k,k); V=env['XI'][env['inds']].reshape(k,k)
 def z(A):return np.asarray(A.real,dtype='int64'),np.asarray(A.imag,dtype='int64')
 A=U[56:,:56].copy();B=V[56:,:56].copy()
 for i in range(2*n):
  a,b=z(I+(1 if i<n else -1)*g[0]);r=slice(4*i,4*i+4)
  u,v=A[r,:].copy(),B[r,:].copy(); A[r,:]=a@u-b@v;B[r,:]=a@v+b@u
 for i in range(14):
  a,b=z(I-(1 if i<7 else -1)*g[0]);r=slice(4*i,4*i+4)
  u,v=A[:,r].copy(),B[:,r].copy(); A[:,r]=u@a-v@b;B[:,r]=u@b+v@a
 for j in range(7):
  rowsq=list(range(4*j,4*j+4))+list(range(4*(j+7),4*(j+8)))
  v=F(sum(int(y)**2 for X in (A,B) for y in X[:,rowsq].ravel()),16*S*S)
  assert v<F(1,10)
  ans[j]+=c*(v+(F(2,3)+3*E)*3*E)

  for i in range(n):
   rr=list(range(4*i,4*i+4))+list(range(4*(i+n),4*(i+n+1)))
   val=F(sum(int(y)**2 for X in (A,B) for y in X[np.ix_(rr,rowsq)].ravel()),16*S*S)
   assert val<F(1,9)
   peredge[i][j]+=c*(val+(F(2,3)+3*E)*3*E)

print('native extra projected squared Frobenius upper',*[float(x) for x in ans],flush=True)
print('all actual overlapping endpoints:',len(eset&{y for x,j in extra for y in (x,sh(x,j))}),flush=True)

for e,fs in zip(extra,peredge):print(e,[float(x) for x in fs])
