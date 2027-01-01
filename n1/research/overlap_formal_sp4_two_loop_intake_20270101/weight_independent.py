from fractions import Fraction as F
from math import factorial
import subprocess
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
# An independent direct expansion of the displaced spokes, not the positive beta recursion.
def mul(p,q):
 out=defaultdict(int)
 for a,x in p.items():
  for b,y in q.items():out[tuple(i+j for i,j in zip(a,b))]+=x*y
 return {k:v for k,v in out.items() if v}
def add(*ps):
 out=defaultdict(int)
 for p in ps:
  for k,v in p.items():out[k]+=v
 return {k:v for k,v in out.items() if v}
def neg(p):return {k:-v for k,v in p.items()}
one={(0,0,0,0):1}
def var(i):return {tuple(int(j==i) for j in range(4)):1}
u,v,s,t=map(var,range(4));U,V,S,T=[add(one,neg(x)) for x in (u,v,s,t)]
# n=1 endpoints are (1-s,s),(t,1-t), simplex (s,t).
X1=(S,s);Y1=(t,T)
# n=2 endpoints as derived directly from X=sum of Y_j, Z=v_2 Y_2+(1-v_2)z_3.
X2=(add(U,mul(mul(u,S),V)),mul(mul(u,S),v),mul(u,s));Y2=(mul(t,V),mul(t,v),T)
@lru_cache(None)
def power(n,side,i,e):
 p=(X1,Y1)[side][i] if n==1 else (X2,Y2)[side][i]
 return one if e==0 else mul(p,power(n,side,i,e-1))
def integral(n,a,b):
 p=one
 for side,seq in enumerate((a,b)):
  for i,e in enumerate(seq):p=mul(p,power(n,side,i,e))
 # n=1 uniform simplex; n=2 actual density u_1 v_1 v_2, unit square then simplex.
 ans=F(0)
 for (i,j,k,l),c in p.items():
  if n==1:assert i==j==0;ans+=F(c*factorial(k)*factorial(l),factorial(k+l+2))
  else:ans+=F(c*factorial(k)*factorial(l+1),(i+2)*(j+2)*factorial(k+l+3))
 return ans
prime=2**31-1;counts={1:0,2:0}
for line in subprocess.check_output([str(Path(__file__).resolve().parent/'weight_dump')],text=True).splitlines():
 n,*row=map(int,line.split());a=row[:n+1];b=row[n+1:-1];actual=row[-1];ref=integral(n,a,b);want=(ref.numerator*pow(ref.denominator,-1,prime))%prime
 assert want==actual,(n,a,b,ref,want,actual)
 counts[n]+=1
print('PASS direct rational displaced-spoke moments:',counts)
