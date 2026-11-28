from fractions import Fraction as F
from hashlib import sha256,sha1
from pathlib import Path
from itertools import product,permutations
from math import isqrt
p=Path(__file__).resolve().parent
s=(p/'native_note15.md').read_bytes()
assert sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()=='e1a695158d0d8dc34b9537e7fa439afc77c68f79'
assert b"D'=b-b^2" in s
assert b'1.4 Shortest paths, transports' in s
mark=((0,1,0,0),2)
def sh(x,k,di):return tuple((a+(di if j==k else 0))%6 for j,a in enumerate(x))
def edges(r):
 steps=[(j,z) for j,z in enumerate(r) if z]
 counts=0;hits=0
 for seq in permutations(steps):
  x=(0,0,0,0);h=0
  for j,di in seq:
   y=sh(x,j,di)
   h+=((x if di==1 else y),j)==mark
   x=y
  assert x==tuple(i%6 for i in r)
  counts+=1;hits+=int(h>0)
 return F(hits,counts)
f={r:edges(r) for r in product((-1,0,1),repeat=4)}
hit={r:v for r,v in f.items() if v}
assert len(hit)==9 and sum(x*x for x in hit.values())==F(7,18)
assert all(r[1:3]==(1,1) and v==1/F(sum(i!=0 for i in r)*(sum(i!=0 for i in r)-1)) for r,v in hit.items())
N=1/(F(1295,2592)-9*F(3,1000));delta=F(1,2592)
def sq(x):return F(1+isqrt((x*10**20).__floor__()),10**10)
LQ=F(2,9)*sq(F(7,18))
PS=sq(1+2*delta*N*N)
B=sq(N+delta*N*N)
dc=2*LQ*PS*B
assert LQ<F(139,1000) and PS<F(1002,1000) and B<F(1456,1000)
assert dc<F(406,1000)
theta=F(3001,10**6)
assert theta-theta**3/24>F(3,1000) # chord(theta)> .003 by lower Taylor
assert dc*theta<F(122,100_000)
print('PASS original 9 true path endpoints, hit-weight squared sum',sum(x*x for x in hit.values()))
print('PASS original uniform carried Q-only contact and integrated radius cost',float(dc),float(dc*theta))
# Same genuine charged one-link path moves BOTH D and Q.  Propagate the
# direct-Q derivative, not the assertion that the TOTAL derivative has this sign.
Ddot=F(2)
NQ=N*N*(Ddot+2*LQ)+N*LQ
Sd=dc+Ddot*B*B
cont=2*(Sd*LQ*B+PS*2*LQ*B+PS*LQ*NQ)
assert cont<6
u=F(1,4000);c=(1-u*u)/(1+u*u);s=2*u/(1+u*u)
assert c*c+s*s==1 and F(1,10**16)<2-2*c<F(9,10**6)
assert F('0.006368')-cont*2*u>F('0.0034')
print('PASS direct Q contact Lipschitz along actual D+Q link path',float(cont),'genuine nonflat marked endpoint lower magnitude >.0034')
