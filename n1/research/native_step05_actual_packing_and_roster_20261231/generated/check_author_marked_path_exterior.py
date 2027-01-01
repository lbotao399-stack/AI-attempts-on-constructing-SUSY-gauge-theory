from fractions import Fraction as F
from itertools import product
def mul(a,b):
 r={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   r[i|j]=r.get(i|j,F(0))+s*x*y
 return {i:x for i,x in r.items() if x}
def add(a,b):
 r=a.copy()
 for i,x in b.items():r[i]=r.get(i,F(0))+x
 return {i:x for i,x in r.items() if x}
def apply_map(v,B,m):
 # m external occurrence-distinct generators retained in original order.
 out={}
 for mask,c in v.items():
  w={0:c}
  for i in range(mask.bit_length()):
   if not mask>>i&1:continue
   row={1<<i:F(1)} if i<m else {1<<(m+j):B[j][i-m] for j in range(len(B))}
   w=mul(w,row)
  out=add(out,w)
 return out
def rows(A):return [[sum(v,F(0)) for v in row] for row in A]
checks=0
for k in range(1,8):
 # True per-entry path labels two and three, intermediate 2.
 A=[[[F(i+j+k,7),F((-1)**(i+j),11)] for j in range(2)] for i in range(2)]
 B=[[[F(i-j+k,9),F(1,13),F((-1)**(i+j),17)] for j in range(3)] for i in range(2)]
 a,b=rows(A),rows(B)
 C=[[[x*y for j in range(2) for x in A[i][j] for y in B[j][h]] for h in range(3)] for i in range(2)]
 c=rows(C)
 assert all(len(C[i][h])==12 for i in range(2) for h in range(3))
 assert all(c[i][h]==sum(a[i][j]*b[j][h] for j in range(2)) for i in range(2) for h in range(3))
 for mask in range(32): # 2 external +3 physical source slots
  v={mask:F(mask+1,5)}
  assert apply_map(apply_map(v,b,2),a,2)==apply_map(v,c,2)
  checks+=1
 for mark in [1,2,3]:
  assert apply_map({mark:F(1)},c,2)=={mark:F(1)}
  checks+=1
print('PASS',checks,'exact occurrence-marked exterior compositions through true path product rosters')
# Two external even labels: commuting square-zero bank, separate from
# two external odd labels in the exterior bank.
def evprod(f,g):
 out={}
 for S in range(4):
  r={}
  for A in range(4):
   if A&S!=A:continue
   r=add(r,mul(f.get(A,{}),g.get(S^A,{})))
  out[S]=r
 return out
def evmap(f,B):return {S:apply_map(v,B,2) for S,v in f.items()}
for k in range(1,6):
 f={S:{m:F((S+1)*(m+1),31*k) for m in range(32) if (m+S+k)%4==0} for S in range(4)}
 g={S:{m:F((-1)**m*(m+1),13*k) for m in range(32) if (m+S+k)%5==0} for S in range(4)}
 assert evmap(evprod(f,g),c)==evprod(evmap(f,c),evmap(g,c))
 assert evmap(evmap(f,b),a)==evmap(f,c)
 checks+=2
print('PASS',checks,'including even square-zero subset convolution with odd/physical exterior')
