import math,itertools,json
import sys; sys.set_int_max_str_digits(0)
from fractions import Fraction as F
D=set(); den=[]
for x in range(216):
 for a in (1,2,3):
  v=[(19*x+5*a+7*j)%29-14 for j in range(3)]
  sq=sum(t*t for t in v)
  d=math.lcm(*(F(c,1600+sq).denominator for c in (1600-sq,*[80*w for w in v])))
  if (x,a) in ((0,1),(35,1)):d=math.lcm(d,2)
  D.add(d);den.append(d)
L=math.lcm(2,*D)
assert L==172744921708110863035841409760890
# Exact valuations using k_e<=6 and sum k_e<=1294 for each Grassmann monomial.
primes=[]
for q0 in range(2,max(D)+1):
 if all(q0%k for k in range(2,math.isqrt(q0)+1)) and L%q0==0:primes.append(q0)
def val(d,p):
 t=0
 while d%p==0:d//=p;t+=1
 return t
powers=32*8**1294
for p in primes:
 vals=sorted((val(d,p) for d in den),reverse=True)
 weighted=[k for k in vals for t in range(6)]
 powers*=p**(2*sum(weighted[:1294])+sum(vals[:4]))
circ=math.prod(d**12 for d in den)
assert powers<=32*8**1294*circ*L**4
rank=sum(math.comb(431,k)*35**(431-k)*56**k for k in range(5))
N=486*powers*powers*136**2*rank
dig=len(str(N)); assert 10**(dig-1)<N<10**dig
q0=F(1);s0=q0
for k in range(1,65):q0=q0*8/k;s0+=q0
tail=q0*8/F(65)/(1-F(8,66))
assert 2980<s0<s0+tail<2981
def b(n):
 t=F(4**n,math.factorial(n));s=t
 for k in range(1,80):
  t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
assert b(1)[1]<400 and b(3)[1]/b(1)[0]<F(2,3) and b(6)[0]/b(1)[1]>F(1,10)
assert F(400,4*2980)<F(1,29)
assert 2981**1296 < 10**3933*29**390
assert 10*2981**972 <10**3379
# The selected transverse triangular axial graph and an independent gauge-fixing tree.
S=list(itertools.product(range(6),repeat=3))
tree={(x,y,z,0) for x,y,z in S if x<5}|{(0,y,z,1) for y,z in itertools.product(range(6),repeat=2) if y<5}|{(0,0,z,2) for z in range(5)}
selected={(x,y,z,0,a) for x,y,z in S if x<5 for a in (1,2)}|{(0,y,z,1,2) for y,z in itertools.product(range(6),repeat=2) if y<5}
assert len(tree)==215 and len(selected)==390
# Reproducing exterior tree must avoid both active links; find connected component.
forbidden={(0,0),(35,0)}
seen={0};back=[0]
id={s:i for i,s in enumerate(S)}
while back:
 i=back.pop()
 for j,sg in itertools.product(range(3),(-1,1)):
  k=id[tuple((a+(sg if h==j else 0))%6 for h,a in enumerate(S[i]))]
  raw=(i,j) if sg>0 else (k,j)
  if raw not in forbidden and k not in seen:seen.add(k);back.append(k)
assert len(seen)==216
src=[27980,29404,1966,14581]
assert math.prod(sum(s*t for s,t in zip(sig,src))%40961 for sig in itertools.product((-1,1),repeat=4))%40961==7308
print(json.dumps({'stereographic_common_denominator':L,'nonzero_norm_mod40961':7308,'linked_free_exterior_count':431,'orthogonal_reproducing_denominator_decimal_digits':len(str(N)),'Haar_Pi_mixed_norm_sq_gt_power10':-dig,'Haar_mixed_inverse_heat_excess_gt_power10':-dig-1,'normalized_Wilson_mixed_positive_mark_gt_power10':-dig-1-3933,'normalized_Haar_mixed_tilt_increment_gt_power10':-dig-1-3379,'spatial_S_partition_upper':'29^-390'}))

