from fractions import Fraction as F
from math import factorial
from functools import lru_cache
@lru_cache(None)
def cc(j,hi):
 x=F(j,1000)
 return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(7 if hi else 6))
def ss(x,hi):
 return x-x**3/6+(x**5/120 if hi else 0)
def build_tail(Q, up, dn, exp_int):
 def ec(x,b):return F(exp_int((up if b else dn)(x),b),Q)
 def ch(x,b):return (ec(x,b)+ec(-x,b))/2
 def tail(a):
  t=F(253,1000); D=a*t
  innercells=[(j,min(253,j+17)) for j in range(0,253,17)]
  iv=[sum(up(C*C*ec(48*(C-1)-a*F(j,1000),True)) for j in range(l,h) for C in [cc(j,True)]) for l,h in innercells]
  yy=[D*j/36 for j in range(37)]
  cy=[ch(y,False) for y in yy[:-1]]
  assert min(cy)>0
  cuts=[253,275,300,335,365,400,450,500,600,700]
  result=F(0)
  for l,h in zip(cuts,cuts[1:]):
   num=sum(dn(C*C*ec(48*(C-1)-a*F(j+1,1000),False)) for j in range(l,h) for C in [cc(j+1,False)])
   dv=0
   for (l0,h0),w in zip(innercells,iv):
    r=ss(F(l0,1000),False)/ss(F(h,1000),True)
    assert 0<=r<1
    m=max([F(1)]+[ch((1-r)*D+r*y,True)/v for y,v in zip(yy[1:],cy)])
    dv+=up(F(w,Q)*m)
   assert num>0 and dv>0
   result+=F(num,dv)
  return result/(1+result)
 return tail
