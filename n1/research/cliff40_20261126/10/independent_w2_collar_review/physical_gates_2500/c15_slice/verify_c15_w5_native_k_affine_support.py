from fractions import Fraction as F
from itertools import product
fine=list(product(range(6),repeat=4)); coarse=list(product(range(2),repeat=4))
C=(0,0,0,0)
shift=lambda x,i,n:tuple((v+(j==i))%n for j,v in enumerate(x))
E=[(x,i,shift(x,i,2)) for x,i in product(coarse,range(4))]
assert len([e for e in E if C in (e[0],e[2])])==8
assert sum(i==0 and x[0]==0 for x,i,y in E)==8
assert sum(x[0]==1 for x in fine)==216
centers={((c+d)%6):c for c in (0,3) for d in (-1,0,1)}
assert centers[1]!=centers[2]
# Verify all actual fundamental plaquette counts for a uniform sheet:
starts=[]
def sheet(e):return int(e[1]==0 and e[0][0]==1)
for a in fine:
 for i in range(4):
  for j in range(i+1,4):
   assert sheet((a,i))+sheet((shift(a,i,6),j))-sheet((shift(a,j,6),i))-sheet((a,j))==0
e=F(1,10**22); d=600*43**4*21*e
assert F(17,5)-8*d>3 and 14-16*d>13
assert F(8,216)==F(1,27)
assert 8*(1-(1-e*e)/(1+e*e))/216==2*e*e/(27*(1+e*e))
print("PASS true orbit cap reference constants and original intercell flat sheet telescope")

