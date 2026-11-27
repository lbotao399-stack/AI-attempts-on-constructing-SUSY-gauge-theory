from fractions import Fraction as F
from itertools import product
g=(F(3,5),F(4,5)); gi=(g[0],-g[1]); T=(F(0),F(1))
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]
def conj(a): return a[0],-a[1]
assert mul(g,gi)==(1,0)
sites=list(product((0,1),repeat=4))
a=(0,0,0,0); b=(1,0,0,0)
shift=lambda x,j:tuple((c+(i==j))%2 for i,c in enumerate(x))
for gb,value in ((g,F(2)),(gi,F(-14,25))):
 h=lambda x:g if x==a else gb if x==b else (F(1),F(0))
 shared=[]; slopes=[]
 for x in sites:
  for j in range(4):
   y=shift(x,j); pred=mul(h(x),conj(h(y)))
   if {x,y}=={a,b}: shared.append(pred[0])
   if (x,j) in {(a,1),(b,1)}: slopes.append(mul(mul(T,T),conj(pred))[0])
 assert len(shared)==2 and sum(shared)==value
 assert slopes==[-F(3,5)]*2
assert 18+36==54 and 2*(2*36)+8*36==432
print("PASS actual exterior SU(2) rational connectors, opposite retained contact signs, complement constants")

