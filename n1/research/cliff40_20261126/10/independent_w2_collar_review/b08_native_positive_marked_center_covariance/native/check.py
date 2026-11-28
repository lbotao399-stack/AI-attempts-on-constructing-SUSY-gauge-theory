from fractions import Fraction as F
from math import prod
from itertools import product
N=36;V=N**4;Vs=N**3;M=3*V+1;t=12
delta=F(1,2**23);q0=48*delta
G=700;u=F(31,10);v=F(16,5);b=F(11,5)
assert (F(1,648)-16*delta)*G>1
assert u*(1+G*16*delta)<v
e=4*216*(2*q0*v*b+u*v*b*b*16*delta+q0*q0*G)
assert 2*F(4,5)**2*F(24,25)-e>1
assert F(1434,100)*(F(26,5)+24*delta)<75
assert F(11,4)**2<8
assert F(1,1)+F(8,5*N)+24*delta<F(21,20)
assert F(15)*(F(8,5*N)+24*delta)<1
assert N*delta<F(1,100)
# Orient literal time-0, plane-01, true exact pattern in complex Cartan subgroup.
I=(F(1),F(0));q=(F(3,5),F(4,5))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]
def inv(a):return a[0],-a[1]
corners=[[(0,1),(1,1),(0,-1),(1,-1)],[(1,1),(0,-1),(1,-1),(0,1)],[(0,-1),(1,-1),(0,1),(1,1)],[(1,-1),(0,1),(1,1),(0,-1)]]
def get(s):
 out=[]
 for walk in corners:
  x=[0,0];w=I
  for i,k in walk:
   if k<0:x[i]-=1
   u=q if i==1 and x[0]%36 in (1,12,13) else I
   if i==0 and x==[0,0]:u=(F(s),0)
   w=mul(w,u if k>0 else inv(u))
   if k>0:x[i]+=1
  assert x==[0,0];out.append(w[1])
 return out
assert get(1)==[F(4,5),0,0,F(4,5)]
assert get(-1)==[F(-4,5),0,0,F(-4,5)]
bad=74*M+(6+24+15)*V+225
good=74*M+(6+2+15)*V+225
print(dict(native_conditional_electric_variation_lower='1',mark_drift_upper=float(e),H_abs_upper=75,
 physical_conditional_var_floor_exp=225, bad_sector_variance_floor_exp=bad,strong_sector_variance_floor_exp=good))
