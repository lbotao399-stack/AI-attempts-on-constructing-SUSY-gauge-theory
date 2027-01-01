from itertools import product
from fractions import Fraction as F
def add(a,b):
 out=a.copy()
 for k,v in b.items():out[k]=out.get(k,F(0))+v
 return {k:v for k,v in out.items() if v}
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   out[i|j]=out.get(i|j,F(0))+sign*x*y
 return {k:v for k,v in out.items() if v}
def sc(c,a):return {k:c*v for k,v in a.items() if c*v}
def field(p,i):
 # Actual algebraic shape: strength linear odd; pair ordered degree2−6 scalar even.
 if p:return {1<<(i%7):F(2,3),1<<((i+3)%7):F(-1,5)}
 return add({0:F(-6)},mul({1<<(i%7):F(1)}, {1<<((i+1)%7):F(2)}))
def word(par,offset):
 out={0:F(1)}
 for i,p in enumerate(par):out=mul(out,field(p,i+offset))
 return out
checks=0
for k,l in product(range(5),repeat=2):
 # half period [0,10], margin1. Positive lists decreasing.
 w=[F(8)-F(i,3) for i in range(k)]
 v=[F(7)-F(i,4) for i in range(l)]
 wn=[-x for x in reversed(w)]
 ordered=v+wn
 assert all(ordered[i]>ordered[j] for i in range(len(ordered)) for j in range(i+1,len(ordered)))
 checks+=1
 for p in product([0,1],repeat=k):
  for q in product([0,1],repeat=l):
   # Reflection reverses labels, preserves parity; choose raw homogeneous images.
   A=word(tuple(reversed(p)),0);B=word(q,2)
   assert mul(A,B)==sc((-1)**(sum(p)*sum(q)),mul(B,A))
   checks+=1
# Non-parity-preserving Z is a genuine counterexample to a label-based sign.
mixed=add({0:F(1)},{1:F(1)})
odd={2:F(1)}
assert mul(mixed,odd)!=mul(odd,mixed)
checks+=1
print('PASS',checks,'selected ordering, exact parity crossing and unrestricted-Z obstruction')
