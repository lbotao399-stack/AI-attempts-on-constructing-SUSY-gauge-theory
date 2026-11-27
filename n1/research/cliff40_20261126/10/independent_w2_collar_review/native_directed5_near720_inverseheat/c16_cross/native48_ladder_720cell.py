from fractions import Fraction as Q
from itertools import permutations,product
from collections import Counter
import json
z=(0,0); B=[]
for i in range(4):
 for s in (-4,4):B.append(tuple((s,0) if j==i else z for j in range(4)))
for u in product((-2,2),repeat=4):B.append(tuple((a,0) for a in u))
c=[z,(2,0),(1,1),(-1,1)]
for p in permutations(range(4)):
 if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2:continue
 for s in product((-1,1),repeat=3):B.append(tuple(z if not j else tuple(u*s[j-1] for u in c[j]) for j in p))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def mul(x,y):return x[0]*y[0]+5*x[1]*y[1],x[1]*y[0]+x[0]*y[1]
def sm(z):
 r=(0,0)
 for v in z:r=add(r,v)
 return r
def qmul(X,Y):
 s=lambda i,j:mul(X[i],Y[j])
 return (sm([s(0,0),neg(s(1,1)),neg(s(2,2)),neg(s(3,3))]),
 sm([s(0,1),s(1,0),s(2,3),neg(s(3,2))]),
 sm([s(0,2),neg(s(1,3)),s(2,0),s(3,1)]),
 sm([s(0,3),s(1,2),neg(s(2,1)),s(3,0)]))
assert len(set(B))==120
BB={tuple((4*a,4*b) for a,b in q) for q in B}
assert all(qmul(x,y) in BB for x in B for y in B)
g=((1,0),(1,0),z,z)
D=Counter(qmul(qmul(x,g),y) for x in B for y in B)
assert len(D)==600 and set(D.values())=={24}
def u(n,t):
 p,q=(Q(0),Q(0)),(Q(1),Q(0))
 for _ in range(n):
  a=mul(t,q);p,q=q,add((2*a[0],2*a[1]),neg(p))
 return q
S={};t={}
for n in range(0,41,2):
 d=sm(u(n,(Q(X[0][0],4),Q(X[0][1],4))) for X in B)
 assert d[1]==0 and d[0] in (0,120)
 S[n]=Q(d[0],120)
 # Double coset 600 terms also gives character: trace of P D(g) P = trace of mu_D.
 def exact_cos_char(n,a,b):
  s0,s1=mul((Q(a,32),Q(b,32)),(Q(a,32),Q(b,32)))
  s=(2*s0,2*s1)
  A0=(1,0);A1=(4*s[0]-1,4*s[1])
  for _ in range(n//2-1):
   tt=mul((4*s[0]-2,4*s[1]),A1);A0,A1=A1,add(tt,neg(A0))
  return A0 if n==0 else A1
 v=sm(exact_cos_char(n,*X[0]) for X in D)
 assert v[1]==0;t[n]=Q(v[0],600)
assert S[12]==1 and t[12]==-Q(5,16)
assert all(S[n]==0 for n in (2,4,6,8,10,14,16,18))
mu={n:Q(5,21)*S[n]+Q(16,21)*t[n] for n in S}
assert all(mu[n]==0 for n in range(2,20,2))
with open('native48_ladder_720_nodes.txt','w') as f:
 print(len(B)+len(D),file=f)
 for kind,N in [(0,B),(1,sorted(D))]:
  for q in N:print(kind,*(w for v in q for w in v),file=f)
print(json.dumps(dict(original=len(B),double_coset=len(D),degree=19,char_B={n:str(x) for n,x in S.items()},
 char_mu={n:str(x) for n,x in mu.items()},algebraic_nodes=True),indent=2))
