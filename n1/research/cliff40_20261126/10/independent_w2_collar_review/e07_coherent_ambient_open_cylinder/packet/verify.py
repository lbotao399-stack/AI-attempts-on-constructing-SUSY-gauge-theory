from hashlib import sha256,sha1
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
import subprocess,sys
assert len(sys.argv)==3, 'usage: verify.py COHERENT_PACKET_DIR WARD_SOURCE'
base,src=map(Path,sys.argv[1:])
def pin(p,h):
 b=p.read_bytes()
 assert sha256(b).hexdigest()==h, p
 return b
pin(base/'COHERENT.md','f6fd863f5af295a5a0a9d1cc5bf7423fd3c37e9ff6dda6311445c0c967c97850')
b=pin(src,'9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9')
assert sha1(f'blob {len(b)}'.encode()+b'\0'+b).hexdigest()=='05529a8a27a14f7d99d927dc5f1daac5a51e85f5'
print('PASS frozen coherent and CW original bytes',flush=True)
pin(base/'check.py','f2b682f52538111f343ad8b9b75e73ea1f4d994a1ce7488f9400f528a1d13075')
subprocess.run([sys.executable,'-I','-B','-W','error',str(base/'check.py')],check=True)
N=36; V=N**4; E=4*V; M=N//3; r=F(1,2**120)
path={(12,tuple((3*x[j]+(k if j==mu else 0))%N for j in range(3)),mu) for x in product(range(M),repeat=3) for mu in range(3) for k in range(3)}
clov=set()
for mu,nu in combinations(range(3),2):
 for directions in (((mu,1),(nu,1),(mu,-1),(nu,-1)),((nu,1),(mu,-1),(nu,-1),(mu,1)),((mu,-1),(nu,-1),(mu,1),(nu,1)),((nu,-1),(mu,1),(nu,1),(mu,-1))):
  x=[0]*3
  for d,s in directions:
   if s<0: x[d]=(x[d]-1)%N
   clov.add((0,tuple(x),d))
   if s>0: x[d]=(x[d]+1)%N
  assert x==[0]*3
S=len(path|clov)
assert (len(path),len(clov),S)==(15552,30,15582)
x=F(29,1000)
assert x<F(157,50)/108 and x*x/2-x**4/24>F(1,2400)
assert F(1,2400)-F(1,2592)==F(1,32400)>F(1,2**15)
assert F(1,2**15)-48*r>F(1,2**16)
lipschitz=16*(2**16*2**16*2**10+2**7*16*2**32*2**10+2**7*2**16*2**13)
assert lipschitz<2**60<2**65 and 3*r*2**65<F(1,2**53)
assert F(1,2**50)-3*r*2**65>F(1,2**51)
print(f'PASS exact graph: E={E}, t12={len(path)}, probe={len(clov)}, S={S}, lines={N**3}')
print(f'PASS gap, derivative and signed mass exponents: Haar=2^(-{120*(2*E+S)}) pi^(-{S}) 3^(-{N**3}), Pf>=2^(-{96*V})')

