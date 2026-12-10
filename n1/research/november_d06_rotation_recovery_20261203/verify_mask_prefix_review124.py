"""Independent Möbius/overlap and scalar-to-edge NB checks for D06 R124 mask."""
from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
def subsets(i):
 s=i
 while True:
  yield s
  if not s:break
  s=(s-1)&i
# Fixed bounded-overlap primitives on 2 clocks; include a repeated threshold
# tier, and a certificate whose two possible witnesses share primitives.
data=[(0,(0,1),2),(0,(1,2),2),(0,(0,1),3),(1,(0,1),2),(1,(1,2),2),(1,(2,),2)]
def f(m):
 return bool(((m&1) and (m&8)) or ((m&2) and (m&16)) or ((m&4) and (m&32)))
cost=[sum((-1)**(i.bit_count()-j.bit_count())*int(f(j)) for j in subsets(i)) for i in range(64)]
for i,c in enumerate(cost):
 assert abs(c)<=2**i.bit_count()
 if c: assert f(i)
D=max(sum(b==k and j in e for b,e,t in data) for k in range(2) for j in range(3)); assert D==3
tests=0
for a in product(range(4),repeat=6):
 # Actual wordwise feasibility bound is on summed visits, not f's constraints.
 mask=sum((1<<i) for i,(b,e,t) in enumerate(data) if sum(a[j+3*b] for j in e)>=t)
 assert 2*mask.bit_count() <= D*sum(a)
 assert sum(cost[i] for i in subsets(mask))==f(mask)
 for m in range(4):
  rem=sum(cost[i] for i in subsets(mask) if i.bit_count()>m)
  if D*sum(a)<2*(m+1):assert rem==0
 tests+=1
# Alternative scalar recursion for this forced first directed step; reconstruct
# directed endpoints backwards, not via forward 5-choice DP.
dirs=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
x=(1,0,0)
def adj(P):
 o=defaultdict(int)
 for v,k in P.items():
  for d in dirs:o[add(v,d)]+=k
 return o
P=[{x:1},adj({x:1})];P[1][(0,0,0)]-=1
for n in range(2,15):
 s=adj(P[-1])
 for v,k in P[-2].items():s[v]-=5*k
 assert min(s.values())>=0 and sum(s.values())==5**n
 P.append({v:k for v,k in s.items() if k})
@lru_cache(None)
def end(n,v,d):
 if n==0:return int(v==x and d==x)
 a=add(v,neg(d))
 return P[n-1].get(a,0)-end(n-1,a,neg(d))
m=max(end(14,v,d) for v in P[14] for d in dirs)
assert m==6928876
q=Q(13669,100000);rho=5*q
row=sum(q**n*(end(n,x,x)+end(n,(0,0,0),neg(x))) for n in range(1,15))
cert=339*(row+2*Q(m,5**14)*rho**15/(1-rho))
assert cert<Q(9998,10000)
# In the widest claimed 2-square hard mask the unfiltered bare price need
# not reach target: charge the ACTUAL normalized effective mark on lower IE
# orders, not a putative .19050*log w bare coefficient.
assert Q(19050,100000)*Q(19642,10000)<Q(3,8)
print(f'PASS {tests} two-clock bounded-tier overlap Möbius fixtures, charge cap D={D}; independent scalar NB recurrence+backwards directed endpoints, maximum {m}, certified 339R<{float(cert):.9f}+1e-9.')
