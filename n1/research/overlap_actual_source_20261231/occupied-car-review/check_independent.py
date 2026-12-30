from fractions import Fraction as Q
from itertools import product
from random import Random
from math import factorial
r=Random(1655)
def add(a,b):
 c=a.copy()
 for i,x in b.items():c[i]=c.get(i,0)+x
 return {i:x for i,x in c.items() if x}
def scale(a,k):return {i:x*k for i,x in a.items() if x*k}
def c(i,a):return {j|1<<i:x*(-1)**((j&((1<<i)-1)).bit_count()) for j,x in a.items() if not(j>>i&1)}
def d(i,a):return {j^(1<<i):x*(-1)**((j&((1<<i)-1)).bit_count()) for j,x in a.items() if j>>i&1}
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   out=add(out,{i|j:s*x*y})
 return out
cases=0
for p in range(1,4):
 n=2*p
 for plus in product((0,1),repeat=p):
  ref=sum(3<<(2*i) for i,b in enumerate(plus) if b)
  def x(i,a):return scale(c(i^1,a),(-1)**(i%2)) if plus[i//2] else d(i,a)
  def y(i,a):return scale(d(i^1,a),(-1)**(i%2)) if plus[i//2] else c(i,a)
  for m in range(1<<n):
   v={m:1}
   for i in range(n):
    assert y(i,v).get(ref,0)==0
    assert not x(i,{ref:1})
    for j in range(n):
     assert not add(x(i,x(j,v)),x(j,x(i,v)))
     assert not add(y(i,y(j,v)),y(j,y(i,v)))
     assert add(x(i,y(j,v)),y(j,x(i,v)))==(v if i==j else {})
     cases+=1
print('native CAR + correct X reference annihilation',cases)
wc=mut=0
for n in (2,4,6):
 for case in range(5):
  A=[[0]*n for _ in range(n)]
  for i in range(n):
   for j in range(i+1,n):
    A[i][j]=0 if case==0 or (case==1 and i+j!=1) else r.randrange(-2,3);A[j][i]=-A[i][j]
  H={0:0}
  for i in range(n):
   for j in range(i+1,n):H=add(H,{(1<<i)|(1<<j):A[i][j]})
  G={0:1};P={0:1}
  for k in range(1,n//2+1):P=mul(P,H);G=add(G,scale(P,Q(1,factorial(k))))
  F=lambda v:mul(v,G).get((1<<n)-1,0)
  assert F({(1<<n)-1:1})==1
  for m in range(1<<n):
   v={m:1}
   for i in range(n):
    b={}
    for j in range(n):b=add(b,scale(c(j,v),A[j][i]))
    assert F(d(i,v))==F(b)
    if F(d(i,v))!=-F(b):mut+=1
    wc+=1
print('Ward top=1 arbitrary/singular skew exact',wc,'opposite sign rejected',mut)
perm=[(2*(j//3)+k)*3+j%3 for j in range(6) for k in range(2)]
assert sorted(perm)==list(range(12))
assert sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])==6
signs=[(-1)**(3*n**4) for n in (2,4,6,8,20)]
assert signs==[1]*5 and (-1)**(3*3**4)==-1
print('local pair permutation even, physical top sign +1 even-side; odd-side mutation -1')
paircases=wrong=0
for p in range(1,4):
 n=2*p
 for plus in product((0,1),repeat=p):
  ref=sum(3<<(2*i) for i,b in enumerate(plus) if b)
  bra=lambda a:a.get(ref,0)
  def X(i,a):return scale(c(i^1,a),(-1)**(i%2)) if plus[i//2] else d(i,a)
  def F(i,a):return add(d(i,a),scale(c(i^1,a),(-1)**(i%2)))
  for m in range(1<<n):
   v={m:1}
   for i in range(n):
    for j in range(n):
     contact=(1 if plus[i//2] else -1)*(-1)**(i%2) if j==i^1 else 0
     raw=bra(F(j,F(i,v)))
     assert raw+contact*bra(v)==-bra(X(i,X(j,v)))
     if raw-contact*bra(v)!=-bra(X(i,X(j,v))):wrong+=1
     paircases+=1
print('ordered centered contact, repeated slots, same bra/ket',paircases,'wrong contact sign rejected',wrong)
