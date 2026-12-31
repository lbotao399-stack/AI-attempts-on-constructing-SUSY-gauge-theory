from fractions import Fraction as F
from random import Random
from itertools import product
R=Random(432)
def wedge(a,b):
 if set(a)&set(b):return None,0
 return tuple(sorted(a+b)),(-1)**sum(i>j for i in a for j in b)
def mult(A,B):
 out={}
 for a,x in A.items():
  for b,y in B.items():
   k,s=wedge(a,b)
   if s:out[k]=out.get(k,F(0))+s*x*y
 return {k:v for k,v in out.items() if v}
def canonical(word):
 d=()
 s=1
 for i in word:
  d,v=wedge(d,(i,))
  s*=v
  if not s:return None,0
 return d,s
def expand(l):
 terms=[(F(1),())]
 for m in l:
  terms=[(x*y,a+b)for x,a in terms for y,b in m]
 out={}
 for coeff,w in terms:
  d,s=canonical(w)
  if s:out[d]=out.get(d,F(0))+s*coeff
 return {k:v for k,v in out.items()if v}
def poly(m):
 out={}
 for x,w in m:
  k,s=canonical(w)
  if s:out[k]=out.get(k,F(0))+s*x
 return {k:v for k,v in out.items()if v}
n=0
for k in range(1,9):
 for x in range(2*k):
  p=(x+2*k-1)//2%k
  assert x in ((2*p+1)%(2*k),(2*p+2)%(2*k))
  n+=1
 for x in range(k):
  assert ((2*x+1+2*k-1)//2)%k==x
  n+=1
for i in range(360):
 l=[]
 for j in range(R.randrange(1,5)):
  if R.randrange(2):
   l.append([(F(R.randrange(-3,4)),(R.randrange(8),))])
  else:
   l.append([(-F(6),())]+[(F(R.randrange(-2,3)),(R.randrange(8),R.randrange(8))) for _ in range(5)])
 A={():F(1)}
 for m in l:A=mult(A,poly(m))
 assert A==expand(l)
 n+=1
# If a raw Haar fiber product is split into independently normalized
# expectations, cancellation and signed correlation are lost.
weights=[F(1,2),F(1,2)]
q=[1,-1]; r=[-1,1]
assert sum(w*x*y for w,x,y in zip(weights,q,r))==-1
assert sum(w*x for w,x in zip(weights,q))*sum(w*y for w,y in zip(weights,r))==0
n+=1
print('PASS',n,'raw ordered marker products, literal contacts, fine hard-two parent cells; independent fiber factorization rejected')
