"""Independent finite review: original SU2 cube identity, spherical IBP coefficients,
and unprojected colored cut / contracted neutral chronology. Not analytic proof."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product, combinations
from hashlib import sha1
from math import factorial
import runpy, numpy as np
here=Path(__file__).resolve().parent
pins={
'ward_magnetic_cut131.md':('r131_research','1c7b2049a32e605957a13d2730f7aa971806118b'),
'ward_gauge128.md':('r128_research','55de38e35ac8f1ea633fcd4afc45dbee282cc203'),
'verify_ward_gauge128.py':('r128_research','bd2af36d12bebcb266c65fd0fe70966890f16180'),
'trace_dtn_kernel115.md':('r115_research','1cd35b21f0e1e163668cdb32ef8a538dd5f22b18'), 
'shift_dtn119.md':('r119_research','9157e3e23e51341b698f4d8486f44fcd1611127d'),
'shift_dtn_review119.md':('r119_research','8430e551ce7a405d744f5219973a09b802d77619'),
'long_dtn119.md':('r119_research','695a471e40be959e60c88169d28be7bff888f664'),
'long_dtn_review119.md':('r119_research','90360132c86ac2588e8575745026997159840701'),
'hessian_candidate116.md':('r116_research','08adb4dee4839c4e14df91edc954df05e4445e87'),
'ward_middle130.md':('r130_research','b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f'),
'ward_second_score130.md':('r130_research','9162b6e81279cf8e0eb2839332e5d56167f87305')}
def locate(n):
 f,h=pins[n]
 return next(p for p in (here/n,here.parent/f/n) if p.is_file())
for n,(f,h) in pins.items():
 b=locate(n).read_bytes();actual=sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 if h:assert actual==h,(n,actual)

# S³ normalized Haar polynomial moments with exact arithmetic:
# moment of even powers = product((2a-1)!!)/[4*6*...*(2s+2)].
def moment(m):
 if any(i%2 for i in m):return Q(0)
 a=[i//2 for i in m];s=sum(a)
 out=Q(1)
 for k in a:
  for t in range(1,2*k,2):out*=t
 for t in range(s):out/=4+2*t
 return out
def compositions(n,k):
 if k==1:yield (n,);return
 for i in range(n+1):
  for r in compositions(n-i,k-1):yield (i,)+r
def I(g,n,m):
 val=Q(0)
 for a in compositions(n,4):
  w=Q(factorial(n))
  for a_i,g_i in zip(a,g):w*=g_i**a_i/factorial(a_i)
  val+=w*moment(tuple(x+y for x,y in zip(a,m)))
 return val
sph=0
from functools import lru_cache
I=lru_cache(None)(I)
for g in [(Q(1),Q(0),Q(0),Q(0)),(Q(1,2),)*4,(Q(3,5),Q(-4,5),Q(0),Q(0))]:
 for d in range(4):
  for m in compositions(d,4):
   for n in range(6):
    for a in range(4):
     plus=tuple(m[k]+int(k==a) for k in range(4))
     der=Q(0)
     if m[a]:
      minus=tuple(m[k]-int(k==a) for k in range(4));der=m[a]*I(g,n,minus)
     lhs=n*g[a]*I(g,n-1,m) if n else Q(0)
     assert lhs==(n+3+d)*I(g,n,plus)-der
     sph+=1

# Actual original noncommuting Wilson rational fixture: signs and distinct anchors.
z=runpy.run_path(str(locate('verify_ward_gauge128.py')))
for key in ['D','sites','f','A','B','T','dot','at','zero','add','sub','sc','force']:globals()[key]=z[key]
sumverify=0
for tau in D:
 sp=[i for i in D if i!=tau]
 mag=list(combinations(sp,2))
 da_map={(k,r):T(A[tau,r],k) for k,r in product(D,repeat=2)}
 ft_map={(k,r):T(f[k,r],tau) for k,r in product(D,repeat=2)}
 # Evaluate C from the original defining k,r identity, independently separate electric clock terms.
 for x in sites:
  tx=at(x,tau,-1)
  full=Q(0);el=Q(0);sleft=Q(0);spdiv=Q(0);sf=Q(0);mdiv=Q(0)
  for k,r in product(D,repeat=2):
   da=da_map[k,r]
   full+=dot(f[k,r][x],sub(da[x],A[tau,r][x]))
   ft=ft_map[k,r]
   el+= (dot(f[k,r][x],ft[x])-dot(f[k,r][tx],ft[tx]))/4
  for k,i in product(sp,repeat=2):
   ta=da_map[k,i]; xp=at(x,k,-1)
   spdiv+=dot(ta[x],f[k,i][x])-dot(ta[xp],f[k,i][xp])
  for i in sp:
   bsum=zero
   for k in sp:bsum=add(bsum,B[k,i][x])
   sf-=2*dot(A[tau,i][x],bsum)
  for i,j in mag:
   tt=ft_map[i,j]
   mdiv+=(dot(f[i,j][x],tt[x])-dot(f[i,j][tx],tt[tx]))/2
  assert full-el==spdiv+sf-mdiv
  sumverify+=1

# Finite two-link tensor kernel, scalar color terms odd under a joint gauge flip,
# local nontrivial Fock factor C, with physical even projector inserted only at vacant seam.
a=lambda v:np.array(v,dtype=object)
I2=a([[Q(1),Q(0)],[Q(0),Q(1)]])
k0=a([[Q(2),Q(1)],[Q(1),Q(2)]])
ki=Q(1,3)*a([[Q(2),Q(-1)],[Q(-1),Q(2)]])
x0=a([[Q(0),Q(1)],[Q(1),Q(0)]])
m0=a([[Q(1),Q(0)],[Q(0),Q(-1)]])
def kron3(x,y,z):return np.kron(x,np.kron(y,z))
k=kron3(k0,k0,I2);kinv=kron3(ki,ki,I2);K=k@k
G=kron3(x0,x0,I2);P=(kron3(I2,I2,I2)+G)*Q(1,2)
MX=kron3(m0,I2,I2);MY=kron3(I2,m0,I2)
assert np.array_equal(G@K,K@G)
assert np.array_equal(G@MX,-MX@G)
assert np.array_equal(G@MY,-MY@G)
marks=contacts=0
for n in range(1,10):
 # C(U) is positive on each Fock block, genuinely gauge dependent and non-diagonal.
 C=np.zeros((8,8),dtype=object)
 for i,j in product(range(2),repeat=2):
  off=2*(2*i+j)
  # ensure equality under joint flip by explicit XOR parity
  parity=i^j
  block=a([[Q(5+n+parity),Q(1+parity)],[Q(1+parity),Q(3+n+parity)]])
  C[off:off+2,off:off+2]=block
 assert np.array_equal(C@G,G@C)
 assert np.array_equal(MX@C,C@MX)
 X=k@C@k
 ZX=kinv@MX@K@MX@kinv
 ZY=kinv@MY@K@MY@kinv
 assert np.array_equal(ZX@G,G@ZX)
 # Adjacent marked cuts: raw C M K M C M K M C ordinary source chronology.
 # Outer k halves restored: X Z_X X Z_Y X = k C M_x K M_x C M_y K M_y C k.
 assert np.array_equal(X@ZX@X@ZY@X, k@C@MX@K@MX@C@MY@K@MY@C@k)
 # Same cut disjoint stored supports tensorize, preserving complete neutral mark.
 ZXY=kinv@MX@MY@K@MX@MY@kinv
 assert np.array_equal(ZX@ZY,ZXY)
 # Colored one-end projection is illicit, while complete neutral mark survives.
 assert all(v==0 for v in (P@MX@P).flat)
 assert any(v!=0 for v in (P@ZX@P).flat)
 # Coincident overlap: literal marker squared identity, not operator ZX².
 assert not np.array_equal(ZX@ZX,kinv@MX@MX@K@MX@MX@kinv)
 marks+=1;contacts+=1

# Exact R116 midpoint spectral pair hard inequality, with real or imaginary
# parts of a local b and arbitrary positive q. Checked on rational real/complex x,y.
spec=0
for q,x,y,v,w in product([Q(1,10),Q(1,3),Q(1,2),Q(9,10)],range(-2,3),range(-2,3),range(-1,2),range(-1,2)):
 bsum=(x+y)**2+(v-w)**2
 assert bsum<=2*(x*x+v*v+(y*y+w*w)/q)
 for z0 in [Q(1,10),Q(1),Q(4)]:
  N=8
  fu=(1-q**N)*(1-q*q)/((1-q)**2+q*z0)
  assert fu<= max(Q(4)/z0,Q(8))*(1-q**N)*(1-q)
  spec+=1
print(f'PASS {len(pins)} pinned inputs; {sph} exact S^3 IBP coefficients, {sumverify} actual original Cτ chronology and spatial force signs, {marks} unprojected colored/neutral adjacent and distinct-cut examples, {contacts} nonzero overlapping contacts, {spec} midpoint paired arc inequalities.')
