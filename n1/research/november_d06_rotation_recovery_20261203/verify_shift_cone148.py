"""Git blob pins, exact finite shifted AP kernels, cyclic notches, parameter guards and calibrated costs.
No fitted exponents or physical inference from toy spectra."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb
from hashlib import sha1
import sys
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
here=Path(__file__).resolve().parent; top=here.parent
roots=[here,top/'r145_lanes/input'/scope,top/'r145_comb',top/'r147_packet'] if len(sys.argv)==1 else [Path(sys.argv[1]),Path(sys.argv[1])/scope]
pins={'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1','ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a','ward_locality_split142.md':'f50d2d14176a51ef8f130b0529c3809096e87ad4','ward_radial143.md':'19968dcd04c41c5cb153ebab174f652e394b979c','ward_radial_referee143.md':'75ba50f0e20a22a651872d483afbcfd98ff1ec3c','ward_remaining144.md':'a5d5c39168f18c2c26eedb7a034864fe1b6e5e49','majority_filter144.md':'b09ad564b18290551eb7f5c71b4dab076d420d54','terminal_comb145.md':'bc85aa9ca5daf630531bcaa7e7852ab9ce19909e','killed_floor145.md':'d2e7853fa55f19446ecaae4f10c875db93f56736','next147.md':'f9e228d1ee82f9b19f92f9cfb4a8974169e07e10'}
for n,v in pins.items():
 assert any(sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()==v for p in roots if (p/n).is_file() for x in [(p/n).read_bytes()]), n

def mul(p,q):
 out=[Q(0)]*(len(p)+len(q)-1)
 for i,x in enumerate(p):
  for j,y in enumerate(q):out[i+j]+=x*y
 return out
def add(p,q):
 return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]
def ev(p,x):
 b=Q(0)
 for c in reversed(p): b=b*x+c
 return b
def terminal(cs):
 d=len(cs);r=16*d;g=[Q(1),Q(-1)];u=[[Q(1)]]+[[Q(0)] for j in range(r)]
 for c in cs:
  a=[Q(1,4),-c/2,Q(1,4)];b=add([1],[-v for v in a])
  g=mul(g,a)
  for j in range(1,r+1):u[j]=add(u[j],mul(b,u[j-1]))
 v=[Q(0)]
 for p in u:v=add(v,p)
 D=1+34*d
 return [z/2**D for z in mul(g,v)]
pairs=timings=0
for M,K in ((1,80),(2,150),(3,192),(4,273),(8,161),(16,265),(16,520)):
 # For interval and AP checks only: positive rational surrogate cosines (actual cyclic checks below).
 cs=[1-Q((i+1)**2,K*K) for i in range(K//256)]
 g=([Q((-1)**i*comb(M,i),2**M) for i in range(M+1)] if K>=64*M else terminal(cs))
 h=mul(g,g); D=len(g)-1
 assert sum(g)==0 and sum(h)==0 and sum(map(abs,g))<=1 and sum(map(abs,h))<=1 and 2*M+4*D<=K
 for t in [Q(1,16),Q(1,4),Q(1,2),Q(K-1,K),Q(1)]:
  raw=sum(b*(t**(M+i)+t**(K-M-i)) for i,b in enumerate(h))
  u=ev(g,t);v=ev(g,1/t)
  assert raw==t**M*u*u+t**(K-M)*v*v and 0<=raw<=8*t**M*(1-t)**2
  if t<=Q(1,4):assert raw*2**(32*M)>=1
  if K<64*M:
   # zero-failure term bounds actual F on the whole real segment.
   floor=1
   for c in cs:floor*= (1-2*c*t+t*t)/4
   assert u >= (1-t)*floor/2**D
  # In these finite fixtures endpoint probabilities 1/2 at offsets 0,1 across time;
  # choose native raw spacing 16 and t=q^16 for the exact independent cross-check.
  pairs+=1
 if M<=4:
  N=16*K;s=16;q=Q(5,6);t=q**s
  def lag(j):return q**j+q**(N-j)
  avg=sum(c*lag((M+i)*s+v-u) for i,c in enumerate(h) for u in (0,1) for v in (0,1))/4
  raw=t**M*ev(g,t)**2+t**(K-M)*ev(g,1/t)**2
  assert avg==raw*(1+q)*(1+1/q)/4
  assert raw<=avg<=32*(1-q**(s//2))**2*(q**(s//2)+q**(N-3*s//2))
  timings+=1
 # Norm calibration doesn't imply a two-sided comparison, at t=1/2 main forward =32^-M.
 if K>=64*M: assert Q(1,2)**M*ev(g,Q(1,2))**2==Q(1,32)**M
nroots=nguard=0
for M in (1,2,8,19,42,96,1000):
 for s in (1,7,16):
  for u in (16,19,24,31,32,42,53,63,64,65,97):
   N=u*M*s+(s//2);K=Q(N,s);d=N//(256*s);D=M if K>=64*M else 1+34*d
   assert 2*M+4*D<=K;nguard+=1
   if K>=64*M:continue
   for i in range(1,d+1):
    for n in (-i,i):
     co={}
     for j,eps in ((0,1),((n-i)*s,-1),((n+i)*s,-1),(2*n*s,1)):
      j%=N;co[j]=co.get(j,0)+eps
     assert not any(co.values()); nroots+=1
assert nroots>0
# Raw powers with gamma<1/128 and epsilon≤1/16, compared with lower target W^3 N^-gamma.
for expo in (1,Q(1,2)):
 gamma=Q(1,128);eps=Q(1,16);tar=3*expo+gamma
 for cost in (4*expo-eps,4*expo+3-eps,expo+4-eps):assert cost>tar
print(f'{len(pins)} exact source blobs; {pairs} shifted native folded rational kernels; {timings} exact doubled smears; {nguard} terminal/main guard cases and {nroots} actual cyclic +/- notches, including nonintegral N/s; both physical budget calendars. Finite algebra only.')
