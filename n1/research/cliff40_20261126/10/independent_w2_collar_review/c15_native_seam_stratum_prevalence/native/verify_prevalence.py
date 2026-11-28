from fractions import Fraction as F
from itertools import product

g=F(4726,10000)
M=48+16/g+16/g**2
assert M<154
r=F(4,25)
assert 1-r*r/2+r**4/24 < F(79,80)
def ee(x,n=66):
    y=s=F(1)
    for j in range(1,n+1): y*=x/j;s+=y
    return 1/(s+y*x/(n+1)/(1-x/(n+2))),1/s
# 1/2000 grid, first interval encloses entire required cap
dt=F(1,2000)
up=F(0)
lo=F(0)
for i in range(1200):
    a=i*dt;b=a+dt
    if i<320: up+=dt*b*b*ee(77*a*a)[1]
    else: lo+=dt*a*a*(1-b*b/6)**2*ee(77*b*b)[0]
p=up/(up+lo)
assert p<F(3,4)
N=0
for t,y1,y2,y3 in product((1,4),range(6),range(6),range(6)):
    if (y1+y2+y3)%2!=0:continue
    # choose nearest +y2 good edge; all exceptional stencil bonds are y1-directed.
    assert ((y1+(y2+1)%6+y3)%2)==1
    N+=1
assert N==216
cap=F(1013,1000)*F(3,4)**N
assert cap<F(11,10**28)
print(f"safe log Hessian={float(M):.12g} < 154")
print(f"one-link cap conditional upper {float(p):.12g} < 0.75")
print(f"native measured strong-coupling stratum < {float(cap):.12g} < 1.1e-27")

