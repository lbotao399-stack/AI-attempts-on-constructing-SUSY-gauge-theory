from fractions import Fraction as F
from functools import lru_cache
from decimal import Decimal,localcontext,ROUND_FLOOR,ROUND_CEILING
from math import factorial

@lru_cache(None)
def beta(m,h):
    r=F(1)
    for i in range(m):r*=F(2*i+1,2*i+4)
    for j in range(h):r*=F(2*j+3,2*m+2*j+4)
    return r
basis=[(i,j,k) for k in range(5) for i in range(5-k) for j in range(5-k) if (i+k)%2==(j+k)%2==0]
assert len(basis)==19
objs=basis+[(i+1,j+1,k) for i,j,k in basis]+[(i,j,k+1) for i,j,k in basis]
objs += [(i+2,j+2,k) for i,j,k in basis]+[(i+1,j+1,k+1) for i,j,k in basis]+[(i,j,k+2) for i,j,k in basis]
def acquire(mode):
 with localcontext() as ctx:
  ctx.prec=50;ctx.rounding=ROUND_FLOOR if mode==0 else ROUND_CEILING
  def dec(a):return Decimal(a.numerator)/Decimal(a.denominator)
  lu=[dec(F(40)**i/factorial(i)) for i in range(231)]
  sh=[dec(F(8)**i/factorial(i)) for i in range(113)]
  @lru_cache(None)
  def betaD(m,h):
   if m:
    return betaD(m-1,h)*Decimal(2*m-1)/Decimal(2*m+2*h+2)
   if h:
    return betaD(m,h-1)*Decimal(2*h+1)/Decimal(2*h+2)
   return Decimal(1)
  @lru_cache(None)
  def v(i,h):
   first=i%2
   return sum(lu[l]*betaD((i+l)//2,h) for l in range(first,231,2))
  out=[]
  for i,j,k in objs:
    yy=Decimal(0)
    for n in range(k%2,113,2):
      h=(n+k)//2
      yy+=sh[n]/Decimal(n+k+1)*sum(sh[m]*v(i+m,h)*v(j+m,h) for m in range(113))
    out.append(F(yy))
  return out
# Entire omitted absolute integral <1e-29 (use product majorant exp(96)<3^96).
for a,n in ((40,230),(8,112)):
    assert 4*3**96*F(a)**(n+1)/factorial(n+1)/(1-F(a,n+2))<F(1,10**29)
lo=acquire(0);hi=acquire(1)
assert all(0<l<h+F(1,10**29) for l,h in zip(lo,hi))
# The normalization used below can be any fixed positive reference; choose a pure Wilson midpoint.
z=lo[basis.index((0,0,0))]
assert z>10**30
mid=[(l+h)/2/z for l,h in zip(lo,hi)]
err=max((h-l)/2/z+F(1,10**29)/z for l,h in zip(lo,hi))
assert err<F(1,10**37)

