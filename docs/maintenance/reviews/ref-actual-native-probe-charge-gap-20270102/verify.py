from collections import defaultdict
from itertools import product
def mul(A,B):
 out=defaultdict(int)
 for a,u in A.items():
  for b,v in B.items():
   if a&b: continue
   inv=sum((b&((1<<i)-1)).bit_count() for i in range(12) if a&(1<<i))
   out[a|b]+=u*v*(-1)**inv
 return {k:v for k,v in out.items() if v}
def r(i): return {1<<i:1}
def word(*ix):
 p={0:1}
 for i in ix:p=mul(p,r(i))
 return p
def add(*args):
 p=defaultdict(int)
 for q in args:
  for k,v in q.items():p[k]+=v
 return {k:v for k,v in p.items() if v}
def smul(c,A):return {k:c*v for k,v in A.items() if c*v}
checks=0
for i,j,k,l in product(range(12),repeat=4):
 assert mul(word(i,j),word(k,l))==mul(word(k,l),word(i,j));checks+=1
def mixed(a,b):return add(*(word(3*a+c,6+3*b+c) for c in range(3)))
P=add(*(word(c,3+c) for c in range(3)))
Q=add(*(word(6+c,9+c) for c in range(3)))
want=mul(P,Q)
for a,c in product(range(3),repeat=2):
 if a==c: continue
 mon=next(iter(word(a,3+a,6+c,9+c)))
 assert want[mon]!=0
 for i,j,k,l in product(range(2),repeat=4):
  assert mon not in mul(mixed(i,j),mixed(k,l));checks+=1
for i,j,k,l in product(range(6),range(6),range(6,12),range(6,12)):
 assert word(i,j,k,l)==smul(-1,mul(word(i,k),word(j,l)));checks+=1
print('PASS',checks,'exact CAR even-pair commutations, signed mixed regrouping and local singlet color obstruction')
