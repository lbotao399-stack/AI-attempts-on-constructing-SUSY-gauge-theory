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
   if spec!=target:continue
   for d,e in product(range(3),repeat=2):
    if len({d,e,f})!=3:continue
    c1=c2=0
    for A,D,C in product(range(3),repeat=3):
     pc=eps(A,f,D) if hit==0 else eps(f,A,D)
     sg=par([e,d,f] if hit==0 else [e,f,d])
     c1+=pc*eps(A,D,C)*eps(C,e,d)*sg
     c2+=pc*eps(A,e,C)*eps(C,D,d)*sg
    rows[hard,curv,d,e,0]+=co*c1;rows[hard,curv,d,e,1]+=co*c2
expected={}
for d,e in [(1,2),(2,1)]:
 for hard,curv,sg in [(xx,(N,M),-1),(yy,(N,N),1),(zz,(N,),-1),(uu,(M,),1)]:
  expected[hard,curv,d,e,0]=F(sg,3);expected[hard,curv,d,e,1]=F(sg,6)
for d,e in [(0,2),(2,0)]:
 expected[xx,(N,),d,e,0]=F(1,3);expected[xx,(N,),d,e,1]=F(1,6)
assert {k:v for k,v in rows.items() if v}==expected
print('PASS exact literal P two ordered color rows',len(expected))
