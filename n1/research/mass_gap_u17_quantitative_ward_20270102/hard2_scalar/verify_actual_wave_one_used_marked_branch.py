"""Exact numbered exterior and factorial telescope for a fixed selected branch."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from math import factorial
R=Random(20270102)
def wedge(A,B):
 out={}
 for a,x in A.items():
  for b,y in B.items():
   if a&b:continue
   sign=(-1)**sum(1 for i in range(8) if a>>i&1 for j in range(i) if b>>j&1)
   k=a|b;out[k]=out.get(k,F(0))+sign*x*y
 return {k:v for k,v in out.items() if v}
def add(A,B,s=F(1)):
 out=A.copy()
 for k,v in B.items():out[k]=out.get(k,F(0))+s*v
 return {k:v for k,v in out.items() if v}
def prod(A):
 out={0:F(1)}
 for a in A:out=wedge(out,a)
 return out
for _ in range(400):
 n=R.randrange(1,9);base=[];trial=[];fixed=[]
 for i in range(n):
  mask=R.randrange(1<<6)
  a={mask:F(R.randrange(-8,9),11),0:F(R.randrange(-8,9),13)}
  if R.randrange(3)==0:b=a.copy();fixed.append(i)
  else:b={mask:F(R.randrange(-8,9),11),0:F(R.randrange(-8,9),13)}
  base.append(a);trial.append(b)
 s={}
 for j in range(n):
  delta=add(trial[j],base[j],-1)
  if j in fixed:assert not delta
  s=add(s,prod(trial[:j]+[delta]+base[j+1:]))
 assert add(prod(trial),prod(base),-1)==s
 # The same original first exponent factorial is outside the exact signed product difference.
 counts=[R.randrange(5) for j in range(4)];div=F(1)
 for k in counts:div/=factorial(k)
 assert {k:v*div for k,v in s.items()}=={k:v*div for k,v in add(prod(trial),prod(base),-1).items()}
# Exact positive numbered marker counting on a bounded polynomial (not an infinite-tail claim).
for _ in range(100):
 x=F(R.randrange(1,10),13);m=R.randrange(1,12)
 assert sum(F(k)*x**k/factorial(k) for k in range(m+1))==x*sum(x**k/factorial(k) for k in range(m))
print('PASS 400 exact signed exterior same-branch telescopes and same first divisor; 100 numbered positive mark factorial checks')
