from fractions import Fraction as F
from itertools import combinations
from collections import Counter
subs=[set(s) for n in range(1,6) for s in combinations(range(5),n)]
n=0
for S in subs:
 for T in subs:
  pm=lambda x:F(int(x in S),len(S))
  pp=lambda x:F(int(x in T),len(T))
  tv=sum(abs(pm(x)-pp(x)) for x in range(5))/2
  assert tv==1-F(len(S&T),max(len(S),len(T)))
  n+=1
R=[0,0,1,3,3,3,4]
C=Counter(R)
for z in range(-10,11):
 for a in range(-5,6):
  dec=lambda r:F((r**3+z)*2-a*(r*r+1),3)
  J=sum(dec(y)-dec(2) for y in R)/len(R)
  assert J==sum(F(v,len(R))*(dec(y)-dec(2)) for y,v in C.items())
  Nj=sum(F(v,len(R))*(y**3-8) for y,v in C.items())
  Bj=sum(F(v,len(R))*(y*y-4) for y,v in C.items())
  assert J==F(2,3)*Nj-F(a,3)*Bj
print(n,'exact uniform-set wall distances; 462 exact roll/body contrast checks')
