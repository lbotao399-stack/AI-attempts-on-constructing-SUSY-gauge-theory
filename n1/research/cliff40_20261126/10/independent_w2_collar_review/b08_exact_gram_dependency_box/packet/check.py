from fractions import Fraction as F
from itertools import product
def clip(x,lo,hi):return max(lo,min(x,hi))
def residual(a,c,m):return c-(a+c-m)**2/(4*a)
def optimum(a0,a1,c0,c1,m):
 out=[(a,clip(a+m,c0,c1)) for a in (a0,a1)]
 out += [(clip(abs(c-m),a0,a1),c) for c in (c0,c1)]
 a=max(a0,c0-m)
 if a<=min(a1,c1-m):out.append((a,a+m))
 return max((residual(a,c,m),a,c) for a,c in out)
n=0; boxes=0
for a0,da,c0,dc,m1 in product(range(1,5),range(1,4),range(5),range(1,4),range(7)):
 a0,da,c0,dc,m1=map(F,(a0,da,c0,dc,m1))
 if a0+c0<=m1:continue
 a1=a0+da; c1=c0+dc
 mx,x,y=optimum(a0,a1,c0,c1,m1)
 assert a0<=x<=a1 and c0<=y<=c1 and residual(x,y,m1)==mx
 for i,j in product(range(9),repeat=2):
    a=a0+da*i/8;c=c0+dc*j/8
    assert residual(a,c,m1)<=mx and residual(a,c,F(0))<=residual(a,c,m1)
    n+=1
 boxes+=1
print(f"PASS exact attained dependent Gram maxima across {boxes} boxes and {n} rational comparisons")
