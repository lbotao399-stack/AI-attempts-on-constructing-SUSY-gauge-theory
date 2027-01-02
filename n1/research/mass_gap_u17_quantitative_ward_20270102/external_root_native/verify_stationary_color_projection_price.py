from itertools import product
from fractions import Fraction as Q
def eps(t):
 a,b,c=t
 if len(set(t))<3:return 0
 return 1 if t in ((0,1,2),(1,2,0),(2,0,1)) else -1
k3=list(product(range(3),repeat=3))
p1=[[Q(eps(a)*eps(b),6) for b in k3] for a in k3]
assert max(sum(abs(x) for x in col) for col in zip(*p1))==1
k4=list(product(range(3),repeat=4))
def pair(t):
 a,b,c,d=t
 return (a==b and c==d,a==c and b==d,a==d and b==c)
patterns=[pair(t) for t in k4]
P=[[sum((Q(i==j,6)-Q(1,30))*x*y for i,x in enumerate(a) for j,y in enumerate(b)) for b in patterns] for a in patterns]
for b,col in zip(patterns,zip(*P)):
 assert sum(abs(x) for x in col)=={0:Q(0),1:Q(7,5),3:Q(9,5)}[sum(b)]
assert max(sum(abs(x) for x in col) for col in zip(*P))==Q(9,5)
# All 6561 entries idempotent exactly.
for i in range(81):
 for j in range(81):
  assert sum(P[i][k]*P[k][j] for k in range(81) if P[i][k] and P[k][j])==P[i][j]
print('PASS: exact 27x27 epsilon and 81x81 pairing projector l1 norms 1, 9/5; all 6561 degree-two idempotency entries')
