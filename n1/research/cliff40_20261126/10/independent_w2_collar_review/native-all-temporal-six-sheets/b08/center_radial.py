from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
def around(v,upper): return v.next_plus() if upper else v.next_minus()
def expb(v,upper): return around(v.exp(),upper)
def sqb(v,upper): return around(v.sqrt(),upper) if v else D(0)
N=10000
theta=8500
hl=D('-.0154');hu=D('-.0152')
dl=4*hl*(1+hl);du=4*hu*(1+hu)
def scan(upper):
 with localcontext() as c:
  c.prec=50;c.rounding=ROUND_CEILING if upper else ROUND_FLOOR
  dx=D(1)/N
  full=D(0);inside=D(0);outside=D(0);neu=D(0);gen=D(0);ev=D(0)
  for i in range(N):
   a=i*dx;b=(i+1)*dx
   vl=1-b*b;vh=1-a*a
   v=vh if upper else vl
   d=1+(du if upper else dl)*(vl if upper else vh)
   # Original SU2 centre average mapped exactly to SO3 Haar. Common factors cancel.
   ew=expb(-48*(1-(b if upper else a)),upper)+expb(-48*(1+(a if upper else b)),upper)
   w=dx*sqb(v,upper)*ew
   Z=w*d*d
   full+=Z
   if i<theta:outside+=Z;continue
   inside+=Z
   neu+=w*D(4)/3*(1+2*(hu if upper else hl))*v*d
   gen+=w*2*sqb(v,upper)*d*sqb(d,upper)
   ev+=Z*v
  return full,inside,outside,neu,gen,ev
L=scan(False);U=scan(True)
with localcontext() as c:
 c.prec=50;c.rounding=ROUND_CEILING
 p=U[2]/L[0];nhi=U[3]/L[1];ghi=U[4]/L[1];vhi=U[5]/L[1]
 print('qualified exact center-summed free defect/tail upper, truncated neutral/global/v upper',p,nhi,ghi,vhi)
 assert p<D('.002268') and nhi<D('.07917') and ghi<D('.46') and vhi<D('.061')
with localcontext() as c:
 c.prec=50;c.rounding=ROUND_FLOOR
 nlo=L[3]/U[1]
 print('truncated exact free neutral lower',nlo)
 assert nlo>D('.0768')
from fractions import Fraction as F
mass=(1-F(106,100)*F(2268,10**6))**40
assert mass>F(908,1000)
print('physical conditional 40-promoted joint collar lower',float(mass))
