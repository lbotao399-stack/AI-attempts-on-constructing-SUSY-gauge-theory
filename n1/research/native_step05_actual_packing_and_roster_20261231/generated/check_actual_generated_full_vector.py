from fractions import Fraction as F
from itertools import product
def add(a,b):
 r=a.copy()
 for k,c in b.items():r[k]=r.get(k,F(0))+c
 return {k:c for k,c in r.items() if c}
def scale(a,c):return {k:v*c for k,v in a.items() if c*v}
def mul(a,b):
 r={}
 for i,c in a.items():
  for j,d in b.items():
   if i&j:continue
   s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   r[i|j]=r.get(i|j,F(0))+s*c*d
 return {k:c for k,c in r.items() if c}
def records(w):
 if not w:return [((),(),1)]
 i,*tail=w
 out=[]
 for op,pa,s in records(tail):
  out.append(((i,)+op,pa,s))
  for j,k in enumerate(op):
   out.append((op[:j]+op[j+1:],((i,k),)+pa,(-1)**j*s))
 return out
def direct(n,A,C,T,h):
 # Independent Clifford contraction recursion on input exterior, then
 # literal linear substitution of surviving input generators.
 v={0:F(1)}
 for i in reversed(range(n)):
  u=mul({1<<i:F(1)},v)
  for mask,d in v.items():
   for j in range(i+1,n):
    if mask>>j&1:
     p=(mask&((1<<j)-1)).bit_count()
     u=add(u,{mask^(1<<j):d*(-1)**p*sum(C[i][j],F(0))/h**2})
  v=u
 out={}
 for mask,d in v.items():
  w={0:d}
  for i in range(n):
   if mask>>i&1:
    row={}
    for a,t in zip(A[i],T[i]):row=add(row,{1<<t:a})
    w=mul(w,row)
  out=add(out,w)
 return out
def generated(n,A,C,T,h):
 out={}
 for op,pa,sgn in records(tuple(range(n))):
  for choices in product(range(2),repeat=len(op)+len(pa)):
   w={0:F(sgn)}
   for (i,j),p in zip(pa,choices[len(op):]):
    w=scale(w,C[i][j][p]/h**2)
   for i,p in zip(op,choices):
    w=mul(w,{1<<T[i][p]:A[i][p]})
   out=add(out,w)
 return out
checks=0; hist=0
for n in range(7):
 for seed in range(1,8):
  A=[[F(i+seed,9),F((-1)**(i+seed),7)] for i in range(n)]
  C=[[[F(i+j+seed,13),F((-1)**(i+j),11)] for j in range(n)]for i in range(n)]
  T=[[(i+seed)%4,(2*i+seed)%4] for i in range(n)] # repeated output collisions
  h=F(2,3)
  v=direct(n,A,C,T,h);g=generated(n,A,C,T,h)
  assert v==g;checks+=1
  # Same held record, product of mandatory/frozen/ratio/score values.
  for rare in [False,True]:
   scalar=F(seed,5)*F(-3,7)
   outer=F(2,3)*F(-1,5)*F(4,9)*F(3,11) # two mandatory, frozen, ratio/score
   full=scale(g,scalar*outer) if rare else {}
   for m in range(16):
    scalar_source=(outer*v.get(m,F(0))*scalar if rare else F(0))
    assert full.get(m,F(0))==scalar_source;checks+=1
  hist+=1
print('PASS',checks,'actual full generated vector and same-held scalar payload coefficient checks;',hist,'histories')
