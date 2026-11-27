from fractions import Fraction as Q
from math import factorial
from itertools import product
import json
L=6; verts=list(product(range(L),repeat=3))
edges=[]; inc={x:set() for x in verts}; ed={}
def shift(x,d): return tuple((v+(i==d))%L for i,v in enumerate(x))
for x in verts:
 for d in range(3):
  y=shift(x,d); i=len(edges); edges.append((x,y)); ed[frozenset((x,y))]=i
  inc[x].add(i); inc[y].add(i)
supports=set(); attach=remote=0
for x in verts:
 for d,e in [(0,1),(0,2),(1,2)]:
  y,z,t=shift(x,d),shift(x,e),shift(shift(x,d),e)
  C=frozenset(ed[frozenset(p)] for p in [(x,y),(x,z),(y,t),(z,t)])
  on=set.union(*(inc[v] for v in [x,y,z,t]))-C
  assert len(on)==16
  for k,(u,v) in enumerate(edges):
   if k in C: continue
   E=C|{k}; assert E not in supports
   supports.add(E)
   inside=int(u in (x,y,z,t))+int(v in (x,y,z,t))
   assert inside==(1 if k in on else 0)
   if inside:attach+=1
   else:remote+=1
assert (attach,remote,len(supports))==(10368,406944,417312)
d=(8,12,4)
branch=lambda n,a:sum(d[s] for h in range(n+1) for s in range(3) if abs(a-s)<=h<=a+s)
assert [(branch(n,1),branch(n,2)) for n in (1,4)]==[(36,20),(56,64)]
def Iterm(n,k):return Q(4**(2*k+n),factorial(k)*factorial(n+k))
def Ibox(n,k=25):
 lo=sum(Iterm(n,j) for j in range(k+1))
 ratio=Q(16,(k+2)*(k+n+2))
 return lo,lo+Iterm(n,k+1)/(1-ratio)
v1=Ibox(1)
q2=Ibox(3)[1]/v1[0];q4=Ibox(5)[1]/v1[0]
mult=1+644*(9*q2+25*q4)
assert mult<6867
# Prior unmarked and marked bound at N=128 is stronger than value to transform.
N=128
heat=648*500*2*(N+1)**8*Q(2*4**(N-8),factorial(N-7))**4
F=Q(73,56)**1296*Q(11,4)**11
assert 6867*heat*F*10**332<1
assert 12*6867*heat*F*10**331<1
print(json.dumps(dict(attach=attach,remote=remote,tail_factor_upper=6867,tail_factor_display=float(mult),branches_n1=[36,20],branches_n4=[56,64],unmarked_power=332,marked_power=331)))
