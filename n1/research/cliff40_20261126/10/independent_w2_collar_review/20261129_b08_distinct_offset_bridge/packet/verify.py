from fractions import Fraction as F
from collections import Counter
def law(J):
 q=Counter({0:1})
 for i in range(J):
  r=Counter()
  for k,n in q.items():
   for d in (-1,0,1): r[k+d]+=n
  q=r
 return {k:F(n,3**J) for k,n in q.items()}
for J in range(1,9):
 q=law(J)
 vals=[]
 for k in range(-J-1,J+1):
  f=sum(v for i,v in q.items() if i<=k)
  explicit=sum(a*b for x,a in q.items() for y,b in q.items() if min(x,y)<=k<max(x,y))
  assert explicit==2*f*(1-f)
  vals.append(explicit)
 assert max(vals)==(1-q[0]**2)/2
q=law(4)[0]
assert q==F(19,81)
print(q, q**3*(1-q**2))
