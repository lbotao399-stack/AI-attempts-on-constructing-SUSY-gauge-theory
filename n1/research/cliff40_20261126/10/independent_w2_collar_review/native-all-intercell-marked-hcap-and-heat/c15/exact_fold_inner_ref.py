from fractions import Fraction as F
from math import factorial,tanh
from functools import lru_cache
@lru_cache(None)
def cc(j,hi):
 x=F(j,10000)
 return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(7 if hi else 6))
def ss(x,hi):return x-x**3/6+(x**5/120 if hi else 0)
def intervals(l,h,step):return [(i,min(h,i+step)) for i in range(l,h,step)]
def build_tail(Q,up,dn,exp_int):
 def ec(x,b):return F(exp_int((up if b else dn)(x),b),Q)
 def ch(x,b):return (ec(x,b)+ec(-x,b))/2
 def th(x,b):
  z=ec(2*x,b);return (z-1)/(z+1)
 def max_ratio(r,D):
  # Float is only an untrusted candidate finder. The concavity tangent below
  # rigorously pays the full derivative residual to cover every y in [0,D].
  rr,dd=float(r),float(D)
  l,h=0.,dd
  for _ in range(25):
   m=(l+h)/2
   if rr*tanh((1-rr)*dd+rr*m)>tanh(m):l=m
   else:h=m
  y=min(D,F(int((l+h)*5e6),10**7))
  x=(1-r)*D+r*y
  e0=r*th(x,False)-th(y,True);e1=r*th(x,True)-th(y,False)
  assert e0<=e1
  logerr=max(-y*e0,(D-y)*e1,F(0))
  return max(F(1),ch(x,True)/ch(y,False)*ec(logerr,True))
 def tail(a):
  t=2527
  in_bands=intervals(0,t,35)
  ws=[sum(up(F(j1-j0,10)*C*C*ec(48*(C-1)-a*F(j0,10000),True)) for j0,j1 in intervals(l,h,8) for C in [cc(j0,True)]) for l,h in in_bands]
  cuts=[2527,2650,2800,3000,3200,3400,3600,3800,4000,4300,4600,5000,5500,6000,7000]
  out=F(0)
  for l,h in zip(cuts,cuts[1:]):
   num=sum(dn(F(j1-j0,10)*C*C*ec(48*(C-1)-a*F(j1,10000),False)) for j0,j1 in intervals(l,h,8) for C in [cc(j1,False)])
   dv=0
   for (j0,j1),w in zip(in_bands,ws):
    r=ss(F(j0,10000),False)/ss(F(h,10000),True)
    assert 0<=r<1
    # Use the actual INSIDE latitude as reference, not fixed threshold.
    # D increases with psi; this grouped D upper preserves every pair.
    D=a*F(j1,10000)
    dv+=up(F(w,Q)*max_ratio(r,D))
   assert num>0 and dv>0
   out+=F(num,dv)
  return out/(1+out)
 return tail
