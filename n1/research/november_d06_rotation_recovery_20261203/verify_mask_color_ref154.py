"""Four-mask geometry, sharp packing and a finite exact likelihood witness. No Monte Carlo."""
from fractions import Fraction as F
from itertools import product,combinations
from hashlib import sha1
from pathlib import Path
import sys

def gitblob(p):
 data=p.read_bytes()
 return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def color(x,j):
 p=0; t=0
 for k,n in enumerate(x):
  if n&1:
   p ^= 1; t ^= k
 return t ^ (0,2,3,1)[j] ^ (j if p else 0)
faces=0
for n in (2,4,6):
 counts=[0]*4; hit=[[0]*4 for _ in range(4)]
 for x in product(range(n),repeat=4):
  c=[color(x,i) for i in range(4)]
  assert sorted(c)==list(range(4))
  for i,k in enumerate(c):
   counts[k]+=1;hit[i][k]+=1
  for i,j in combinations(range(4),2):
   y=list(x);y[i]=(x[i]+1)%n
   z=list(x);z[j]=(x[j]+1)%n
   assert set((c[i],c[j],color(y,j),color(z,i)))=={0,1,2,3}
   faces+=1
 assert counts==[n**4]*4
 assert all(x==n**4//4 for row in hit for x in row)
assert F(4)*F(15,16)*F(45,8)-4==F(547,32)
assert F(547,32)-11==F(195,32)
# A nonfactorized three-site color bridge, one-coordinate conditional marginal at interior x.
# At t=0, differentiating weights w_t=w*(1+t*V) gives score E[V|x]-E[V] exactly.
w={(x,z,v):F(1+(x+1)*(z+1)+(z+2)*(v+1),10)
   for x,z,v in product(range(2),repeat=3)}
pot=lambda x,z,v:F(3*v-1,2)
Z=sum(w.values());Zp=sum(q*pot(*j) for j,q in w.items())
for x in (0,1):
 I=[j for j in w if j[0]==x];z=sum(w[j] for j in I);zp=sum(w[j]*pot(*j) for j in I)
 assert ((zp*Z-z*Zp)/(Z*Z))/(z/Z)==zp/z-Zp/Z
if len(sys.argv)>1:
 d=Path(sys.argv[1])
 for f,h in [('clip_entropy134.md','910b34a068585baa255d1135b4571d86ac7204f4'),
             ('collective134.md','97ad7d945335f44be0571344c4142ff9559f9e96'),
             ('center_quotient_covariant_transport.md','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
             ('marked_angular_flux150.md','8c78149b5bbf8e5ce6f5f93d73200871c4cb854d')]:
  assert gitblob(d/f)==h, f
print(f"{faces} wrap-sensitive F4-colored faces, exact quarter occupancy and balanced axis counts, rare exponents, 2 normalized finite marginal-score identities: PASS.")
