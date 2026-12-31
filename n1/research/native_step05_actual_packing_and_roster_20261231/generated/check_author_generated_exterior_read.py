from fractions import Fraction as F
from itertools import product,permutations
# Finite coefficient interface: arbitrary author slot enumeration e.
# The exterior relation depends on the selected order, not its name.
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   out[i|j]=out.get(i|j,F(0))+sign*x*y
 return {m:c for m,c in out.items() if c}
def add(a,b):
 z=a.copy()
 for i,c in b.items():z[i]=z.get(i,F(0))+c
 return {m:c for m,c in z.items() if c}
def scale(s,a):return {i:s*c for i,c in a.items() if s*c}
def word(w):
 z={0:F(1)}
 for i in w:z=mul(z,{1<<i:F(1)})
 return z
def canonical(w):
 if len(set(w))!=len(w):return {}
 inv=sum(i>j for n,i in enumerate(w) for j in w[n+1:])
 return {sum(1<<i for i in w):F((-1)**inv)}
def reindex(a,e):
 return {sum(1<<e[i] for i in range(len(e)) if m>>i&1):c*(-1)**sum(e[i]>e[j] for i in range(len(e)) if m>>i&1 for j in range(i+1,len(e)) if m>>j&1) for m,c in a.items()}
checks=0
for e in permutations(range(4)):
 for k in range(5):
  for w in product(range(4),repeat=k):
   assert reindex(word(w),e)==canonical([e[i] for i in w])
   checks+=1
 # Literal form of target one-face raw strength linear sum and pair including −6.
 strength=add(scale(F(3,7),word([0])),scale(F(-2,5),word([2])))
 strength2=add(scale(F(3,7),word([e[0]])),scale(F(-2,5),word([e[2]])))
 pair={0:F(-6)}
 for i,j,c in [(0,1,F(1)),(1,0,F(-1)),(2,3,F(-1)),(3,2,F(1)),(1,1,F(5))]:
  pair=add(pair,scale(c,word([i,j])))
 pair2={0:F(-6)}
 for i,j,c in [(0,1,F(1)),(1,0,F(-1)),(2,3,F(-1)),(3,2,F(1)),(1,1,F(5))]:
  pair2=add(pair2,scale(c,word([e[i],e[j]])))
 assert reindex(strength,e)==strength2 and reindex(pair,e)==pair2 and pair2[0]==-6
 checks+=2
 inv=tuple(e.index(i) for i in range(4))
 # Complete coefficient read retains all ranks.
 a={m:F(m+1,17) for m in range(16)}
 assert reindex(reindex(a,e),inv)==a;checks+=1
print('PASS',checks,'exact author/native exterior order, collision, raw polynomial, complete coefficient tests')
