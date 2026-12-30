from fractions import Fraction as Q
from random import Random
r=Random(1655)
for k in range(1000):
 p=(-1)**(k*(k-1)//2)
 if k%2==0:assert p==(-1)**(k//2)
 else:assert p in (-1,1)
count=0
for n in range(9):
 for k in range(n+3):
  ok=any(k+2*j==n for j in range(n+1))
  assert ok==(k<=n and (n-k)%2==0)
  count+=1
print('1000 reversal parity phases and',count,'degree admissibility cases PASS')
for t in range(1000):
 weight=[Q(r.randrange(0,4),3) for _ in range(10)]
 v=[Q(r.randrange(-8,9),5) for _ in range(10)]
 b=[Q(r.randrange(-8,9),3) for _ in range(10)]
 s=r.choice((-1,1))
 fv=[x if g else Q(999) for x,g in zip(v,weight)]
 fb=[x if g else Q(-123) for x,g in zip(b,weight)]
 iv=sum(g*x for g,x in zip(weight,fv)); ib=sum(g*x for g,x in zip(weight,fb))
 tv=sum(g*s*x for g,x in zip(weight,v));tb=sum(g*s*x for g,x in zip(weight,b))
 assert iv==s*tv and ib==s*tb
 if iv:assert ib/iv==tb/tv
print('1000 weighted support arbitrariness and shared sign ratios exact PASS')
