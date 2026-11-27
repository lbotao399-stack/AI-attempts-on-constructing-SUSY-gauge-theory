from fractions import Fraction as F
from itertools import product
W=lambda r,s:s**11*r**21+s**9*r**23
q=lambda r,s:F(s*s-r*r,s*s+r*r)
Q=lambda b:sum(b**(-i) for i in (13,11,23,25))
def run(lam,A,E,b):
    h=sum(x**36 for x in lam)
    a=e=t=ef=bad=F(0)
    for (i,r),(j,s) in product(enumerate(lam),repeat=2):
        f=W(r,s)/(2*h)
        ef+=f*E[j][i]**2
        bad+=f*E[i][j]**2
        if max(r,s)<b*min(r,s):continue
        t+=f*q(r,s)*r*s*A[i][j]*E[j][i]
        a+=f*abs(q(r,s))*(r*s*A[i][j])**2
        e+=f*abs(q(r,s))*E[j][i]**2
        assert W(r,s)*r*r*s*s==s**13*r**23+s**11*r**25
    assert t*t<=a*e and e<=ef
    return t,a,e,ef,bad
lam=(F(2),F(1)); A=((0,F(3)),(F(3),0)); E=((0,F(2)),(F(5),0))
out=run(lam,A,E,F(2))
assert out[0]!=0 and out[-2]!=out[-1]
scaled=run(tuple(3*x for x in lam),A,tuple(tuple(9*x for x in row) for row in E),F(2))
assert out==scaled
V=36**3; eps=F(75,10**9)/8
for x,limits in [(64,(F(1,10**7),F(12,10**8))),(256,(F(4,10),F(5,10))),(1024,(F(18*10**5),F(21*10**5)))]:
    cap=eps**2/(8*396**2*V*Q(F(x)))
    assert limits[0]<cap<limits[1]
    print('b and electric heat cap',x,float(cap))
print('PASS exact native rails, reverse electric necessity, actual h36 scale and Cauchy caps')
