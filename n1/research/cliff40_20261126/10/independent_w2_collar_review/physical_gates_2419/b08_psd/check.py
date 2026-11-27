from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import combinations,permutations
import json
p=Path(__file__).parent
pins={'physical.md':'aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a',
'flux.md':'49d8e824a7ba295b3c7e03e5957d02cd9471c36e886e49c4b1eac6ffee850014',
'native_matrix.json':'e78fe7bea28353adb1138fb50ef653ec1566cf25985b86fc7416ba0918f7b1ba'}
for a,b in pins.items(): assert sha256((p/a).read_bytes()).hexdigest()==b
N=36
ls=(F(1),F(1,2),F(2,3),F(6,7))
Z=sum(l**N for l in ls)
def w(x,y,t): return x**(N-t-2)*y**(t-2)/Z
def h(x,y,t): return F(1,2)/Z*x**(N-t-3)*y**(t-3)*(y*y-x*x)
def sym(f,x,y,t): return (f(x,y,t)+f(y,x,t))/2
def a(r,s):  # auxiliary exact algebra control, not a claim about original measure
 return (F(r+2*s),F(2*r-s),F(3-r+s))
def gram(t,k):
 return [[sum(k(x,y,t)*a(r,s)[i]*a(r,s)[j] for r,x in enumerate(ls) for s,y in enumerate(ls))
          for j in range(3)] for i in range(3)]
def sgn(p):return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
def det(A):
 from math import prod
 return sum(sgn(p)*prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(len(A))))
def psd(A):
 assert all(A[i][j]==A[j][i] for i in range(len(A)) for j in range(len(A)))
 return all(det([[A[i][j] for j in v] for i in v])>=0 for w in range(1,len(A)+1) for v in combinations(range(len(A)),w))
for t in (4,12,17,18):
 for x in ls:
  for y in ls:
   assert sym(h,x,y,t)==(sym(w,x,y,t+1)-sym(w,x,y,t-1))/2
   assert sym(w,x,y,t)>=0 and sym(h,x,y,t)<=0
 g=gram(t,lambda x,y,t:sym(w,x,y,t))
 dh=gram(t,lambda x,y,t:-sym(h,x,y,t))
 assert psd(g) and psd(dh)
 if t==18:assert not any(map(any,dh))
for x,y in [(ls[0],ls[1]),(ls[2],ls[3])]:
 assert h(x,y,12)*h(y,x,12)<0
# Single transition dominance constant diverges at nearly degenerate transfer.
rat=[]
for r in (F(1,2),F(99,100),F(999999,1000000)):
 term=abs(h(F(1),r,12))/(-sym(h,F(1),r,12))
 assert term==2/(1-r**12)
 rat.append(float(term))
assert rat[2]>100000
# Two authentic spin traces use orthonormal duals C/2,Cgamma0/2; check
# bounded simultaneous projection in one compatible exact 4x4 signature frame.
C=[[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]]
gg=[1,1,-1,-1]
C0=[[C[i][j]*gg[j] for j in range(4)] for i in range(4)]
arr=[[F((i-j)**2+i*n-2*j,7) for j in range(4)] for i,n in enumerate((1,3,6,2))]
tr=lambda q:sum(q[j][i]*arr[i][j] for i in range(4) for j in range(4))
assert sum(u*v for a,b in zip(C,C0) for u,v in zip(a,b))==0
assert sum(tr(q)**2 for q in (C,C0))<=4*sum(x**2 for row in arr for x in row)
p0=json.loads((p/'native_matrix.json').read_bytes())
assert F(p0['exact_C_chi_T_minor'])==F(-16,5625)
print(json.dumps(dict(scope='actual physical transfer theorem plus auxiliary exact finite spectral regression, no interacting source values claimed',
 pins=pins,N=N,check_times=[4,12,17,18],PSD_adjoint_gram=True,PSD_negative_symmetric_derivative=True,
 original_unsymmetric_energy_h_sign_changes=True,near_degeneracy_norm_amplification=rat,exact_previous_native_indefinite_projection_minor=p0['exact_C_chi_T_minor'],
 original_signed_chi_column_closed=False),indent=2))
