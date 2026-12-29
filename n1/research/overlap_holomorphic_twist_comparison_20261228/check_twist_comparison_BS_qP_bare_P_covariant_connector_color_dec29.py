from fractions import Fraction as F
from itertools import product
from collections import defaultdict
N,M=4,5;xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-F(1,12),xx,xx,(M,M)),(F(1,6),xx,yy,(N,M)),(-F(1,12),yy,yy,(N,N)),(-F(1,6),xx,vv,(N,)),(F(1,6),xx,zz,(M,)),(F(1,6),yy,zz,(N,)),(-F(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
rows=defaultdict(F)
for co,X,Y,curv in PT:
 for hit in [0,1]:
  hard=[X,Y][hit];spec=[X,Y][1-hit]
  for f,target in enumerate(targets):
   for d,e in product(range(3),repeat=2):
    if len({d,e,f})!=3:continue
    sg=par([e,d,f] if hit==0 else [e,f,d])
    for mark in ['hard','spec','curv']:
     if mark!='spec' and spec!=target:continue
     if mark=='spec' and (not spec[1] or spec[0]!=target[0]):continue
     if mark=='hard' and not hard[1]:continue
     c=0
     for A,B,D,C in product(range(3),repeat=4):
      pc=eps(A,B,D) if hit==0 else eps(B,A,D)
      if mark=='hard':
       if B==f:c+=pc*eps(A,e,C)*eps(C,D,d)*sg
      elif mark=='spec':
       if C==D:c+=pc*eps(B,e,f)*eps(A,D,d)*sg
      else:
       if B==f:c+=pc*eps(D,e,C)*eps(A,C,d)*sg
     rows[mark,hard,spec,curv,d,e,f]+=co*c
rows={k:v for k,v in rows.items() if v}
for k,v in rows.items():print(k,v)
assert len(rows)==28
assert {mk:sum(1 for k in rows if k[0]==mk) for mk in ['hard','spec','curv']}=={'hard':4,'spec':14,'curv':10}
print('PASS 28 exact P covariant connector color rows')
