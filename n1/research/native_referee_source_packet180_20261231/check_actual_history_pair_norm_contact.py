from fractions import Fraction as F
from itertools import combinations,product
# Paired orientation from original Words mixed block: plus complete sign +,
# minus complete sign -. Two independent physical site blocks, each spin4.
def add(a,b):
 c=a.copy()
 for i,v in b.items():c[i]=c.get(i,F(0))+v
 return {i:v for i,v in c.items() if v}
def scale(a,s):return {i:v*s for i,v in a.items() if v*s}
def mul(a,b):
 c={}
 for i,v in a.items():
  for j,w in b.items():
   if i&j:continue
   n=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   c[i|j]=c.get(i|j,F(0))+(-1)**n*v*w
 return {i:v for i,v in c.items() if v}
def shift(a,k):return {i<<k:v for i,v in a.items()}
def mixed(c,s):
 # X=(a2†,-a1†,a3,a4): mixed csJ, complete four −s².
 return {0:c*c, (1<<0)|(1<<3):c*s, (1<<1)|(1<<2):-c*s,15:-s*s}
def mismatch(plus):
 return {3:F(1)} if plus else {12:F(-1)}
def project(a,w):
 # Actual spin-blind real map from two input site banks to one output bank.
 out={}
 for mask,v in a.items():
  q={0:v}
  for i in range(8):
   if mask>>i&1:q=mul(q,{1<<(i%4):w[i//4]})
  out=add(out,q)
 return out
def norm2(a):return sum(v*v for v in a.values())
def xi(a):return a.get(0,F(0))+a.get(3,F(0))-a.get(12,F(0))-a.get(15,F(0))
def expq(q):
 return add(add({0:F(1)},q),scale(mul(q,q),F(1,2)))
checks=0; cases=0
states=[mixed(F(3,5),F(4,5)),mixed(F(5,13),F(12,13)),mixed(F(1),F(0)),mixed(F(0),F(1)),mismatch(True),mismatch(False)]
for a,b in product(states,repeat=2):
 src=mul(a,shift(b,4))
 for w in [(F(1),F(0)),(F(1,2),F(1,3)),(F(1,7),F(-2,7)),(F(0),F(0)),(F(3,5),F(4,5))]:
  v=project(src,w)
  val=xi(v)
  assert val>=0 and norm2(v)==val*val
  checks+=2
  # C^-1=diag(J,-J), output contact both ends: coefficient ||w||².
  d=sum(x*x for x in w)
  raw=mul(expq({3:d,12:-d}),v)
  diff=add(raw,scale(v,F(-1)))
  # Hilbert operator bound using partial pair expansion. ||η_iη_j∧||≤1.
  assert norm2(diff)<=(2*d+d*d)**2*norm2(v)
  checks+=1;cases+=1
# A genuine signed-density cancellation counterexample to using Jensen backwards:
assert norm2(add({0:F(1)},{0:F(-1)}))==0 and norm2({0:F(1)})+norm2({0:F(-1)})==2
checks+=1
print('PASS',checks,'exact paired complete norm and raw-contact row checks;',cases,'histories')
