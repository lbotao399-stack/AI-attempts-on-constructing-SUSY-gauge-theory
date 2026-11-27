from fractions import Fraction as F
from math import factorial
from itertools import product
import json
a=F(251,1000)
d=F(1)
for mode in product((2,1,-1,-2,-1,1),repeat=3):d*= (1-a*sum(mode)/2)**6
assert d>F(1,10**31)
assert F(819,1000)**4 * (F(249,1000)/(1+3*F(249,1000))) /54>F(1,1000)
def b(m):
    t=F(4**m,factorial(m));h=t
    for k in range(1,65):t*= F(16,k*(m+k));h+=t
    r=F(16,65*(m+65));return h,h+t*r/(1-r)
l0,h0=b(1)
def q(i):
    l,h=b(i+1); return l/h0,h/l0
scale=10**24
def down(v):
    return F((v*scale).numerator//(v*scale).denominator,scale)
def up(v):return -down(-v)
J=20
qL=[];qH=[]
for n in range(J+2):
    if n==0:l=h=F(1)
    else:l,h=q(n)
    qL.append(down(l));qH.append(up(h))
aL=[down((n+1)*qL[n]**6) for n in range(J+1)]
aH=[up((n+1)*qH[n]**6) for n in range(J+1)]
delta=2*(J+2)**2*qH[J+1]**6
assert F((J+3)**2,(J+2)**2)*(F(4,J+3)**6)<F(1,2)
SL=sum((n+1)*aL[n] for n in range(J+1))
SU=sum((n+1)*aH[n] for n in range(J+1))+delta
inds=[(i,j,k) for i,j,k in product(range(J+1),repeat=3) if abs(i-j)<=k<=i+j and (i+j+k)%2==0]
mL=sum(aL[i]*aL[j]*aL[k] for i,j,k in inds)
mU=sum(aH[i]*aH[j]*aH[k] for i,j,k in inds)+3*SU**2*delta
assert SU**3*mU**215<10**79
print(json.dumps(dict(status='PASS',d_free_floor='1e-31',m1_over_Zs='>1e-34',needed_r='<1e-46',
    S6=[float(SL),float(SU)],M3=[float(mL),float(mU)],gauss_prefactor_certified_upper='1e79',
    remaining_Q_sufficient='1e-125',actual_Z_upper_verified=False),indent=2))
