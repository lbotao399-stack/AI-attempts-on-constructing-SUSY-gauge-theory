"""Deterministic exact-rational max envelope for a known quaternion polynomial."""
from fractions import Fraction as F
from itertools import product
from heapq import heappush,heappop
def mul(a,b):
 return min(x*y for x in a for y in b),max(x*y for x in a for y in b)
def powi(a,n):
 if n==0:return (F(1),F(1))
 l,r=a
 if n%2:return l**n,r**n
 return (F(0) if l<=0<=r else min(l**n,r**n),max(l**n,r**n))
def over(p,box):
 lo=hi=F(0)
 for powers,c in p.items():
  z=(c,c)
  for i,n in enumerate(powers):z=mul(z,powi(box[i],n))
  lo+=z[0];hi+=z[1]
 return max(abs(lo),abs(hi))
def chart(z,sign):
 r=sum_interval([powi(x,2) for x in z]); a,b=r
 t=sorted([sign*(1-a)/(1+a),sign*(1-b)/(1+b)])
 return [tuple(t)]+[mul(tuple(2*i for i in x),(F(1)/(1+b),F(1)/(1+a))) for x in z]
def sum_interval(xs):return tuple(sum(x[i] for x in xs) for i in (0,1))
def maxenv(p,limit=10000):
 p={tuple(k):F(v) for k,v in p.items() if v}
 if not p:return F(0),F(0),0
 queue=[]; lower=F(0); count=0
 def add(z,sign):
  nonlocal lower,count
  pt=[((l+r)/2,)*2 for l,r in z]
  lower=max(lower,over(p,chart(pt,sign)))
  upper=over(p,chart(z,sign)); count+=1
  if upper>lower:heappush(queue,(-upper,count,z,sign))
 for sign in (1,-1):add(((F(-1),F(1)),)*3,sign)
 while queue and -queue[0][0]>2*lower:
  if count>=limit:raise ValueError("max envelope budget exhausted; no rejection sampler")
  _,_,z,sign=heappop(queue); j=max(range(3),key=lambda i:z[i][1]-z[i][0])
  a,b=z[j]; mid=(a+b)/2
  for rr in ((a,mid),(mid,b)):add((*z[:j],rr,*z[j+1:]),sign)
 return lower,max(lower,-queue[0][0] if queue else F(0)),count
if __name__=="__main__":
 for p,u in [({(0,0,0,0):1},1),({(2,0,0,0):1},1),({(2,0,0,0):1,(0,0,0,0):F(-1,2)},F(1,2)),({(0,2,0,0):1},1)]:
  a,b,n=maxenv(p);assert a<=u<=b<=2*a
  print(str(a),str(b),n)
 # Polynomial vanishes on S^3 but not in ambient representation: no fake envelope if search exhausts.
 p={(2,0,0,0):1,(0,2,0,0):1,(0,0,2,0):1,(0,0,0,2):1,(0,0,0,0):-1}
 try:maxenv(p,30)
 except ValueError:print("ambient-zero refused")
 else:raise AssertionError("could not refuse unsimplified zero restriction")
