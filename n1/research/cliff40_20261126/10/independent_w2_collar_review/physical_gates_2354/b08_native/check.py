from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'original_haar.json':'d695c286b726167ad70f5da5839b4dd13b42c1006b4fedd9dfe37604867b785b',
      'projective.json':'ac102d74a9730730b527b55fe2e678ba0e9ac37f75c62e940722299452e94035',
      'quotient.json':'f5dd73b461efc05f9a5989de2428d16b6a7cacdb53d197dfa77b53112b3b2af7'}
for k,h in pins.items(): assert sha256((p/k).read_bytes()).hexdigest()==h
V=36**4; N=36; L=4*V; M=3*V+1; d=F(1,2**72); beta=4
assert F(1,648)-F(1,12*V)-16*d>F(1,700)
ns=36**3
p0=json.loads((p/'original_haar.json').read_bytes())
eps=4*ns*(1152*d*700+144*16*d*650*700)
assert eps==256*F(p0['pointwise_mark_drift'])
delta_beta=beta*6*V*d
bound=eps+12*delta_beta
assert bound<F(3,40_000_000)
assert F(1001,1999)<F(501,1000)
mmax=F(501,1000)
assert 4*(4+F(16,25))*mmax < 12
assert (16+4*F(16,25))*mmax < 12
assert 8*d < F(2,5)
# Independent spin-flip generator components determined by *exact* zeros.
def components(H,J):
 if len(H)!=len(J) or any(type(x) is not F for x in (*H,*J)):
  raise ValueError('need exact zero/nonzero H/J; interval crossing is not a symmetry')
 nodes=set(range(len(H))); output=[]
 while nodes:
  group={min(nodes)};front=list(group)
  while front:
   t=front.pop()
   for a,b in [(t,(t+1)%len(H)),((t-1)%len(H),(t-1)%len(H))]:
    if J[a] and b not in group:group.add(b);front.append(b)
  output.append(tuple(sorted(group)));nodes-=group
 return [g for g in output if not any(H[t] for t in g)]
def vanished(S,free):
 return any(len(set(g)&set(S))%2 for g in free)
one=F(1);zero=F(0)
uniform=components([zero]*N,[one]*N)
assert uniform==[tuple(range(N))] and vanished((0,),uniform)
assert not any(vanished((0,t),uniform) for t in (11,12,13))
assert not components([one]*N,[one]*N)
assert components([one,zero,zero,one,zero],[zero,one,zero,zero,zero])==[(1,2),(4,)]
try: components([(-1,1)]*N,[one]*N)
except ValueError: pass
else: raise AssertionError('false zero certified')
def rank(G):
 piv={}
 for x in G:
  while x:
   k=x.bit_length()-1
   if k in piv:x^=piv[k]
   else:piv[k]=x;break
 return len(piv)
assert rank([1]+[(1<<t)^(1<<((t+1)%N)) for t in range(N)])==N
print(json.dumps(dict(scope='native positive Haar orbit-saturated cell, not outer integrals',
 delta=str(d),marks_drift=float(eps),action_exponent_L1_drift=float(delta_beta),
 uniform_conditional_mark_drift=float(bound),Haar_cell_count=2**37,
 Haar_lower_power_exp=221*M-37,older_measure_ratio_strict_lower_power=18*M+37,
 exact_uniform_weight_spin_component_count=len(uniform),sensitive_even_characters_annihilated=False,
 lower_mark_radius_pass=True),indent=2))
