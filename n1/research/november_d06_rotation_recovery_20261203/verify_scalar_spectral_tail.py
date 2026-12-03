from fractions import Fraction as F
from itertools import combinations,product
As=(F(1,2),F(1,3),F(1,5),F(1,10),F(1,20))
Ss=(F(1,100000),F(1,1000),F(1,100),F(1,10),F(1),F(3),F(10))
Zs=(F(1,4),F(1,2),F(1),F(2),F(4),F(5))
def dd(z,v):
    return sum(v[i]/((z[i]-z[(i+1)%3])*(z[i]-z[(i+2)%3])) for i in range(3))
counts=[0,0,0]
for a,s,z in product(As,Ss,list(combinations(Zs,3))):
    w=a*a*s
    for zi in z:w/=s+a*a*zi
    values=[F(7)+F(-4)*zi+s/(a*a*(s+a*a*zi)) for zi in z]
    assert dd(z,values)==w
    u=s/(a*a)
    scaled=u/(a*a)
    for zi in z:scaled/=u+zi
    assert scaled==w
    counts[0]+=1
    assert 0<=w<=a*a/(s*s)
    assert w<=s/(a**4*z[0]*z[1]*z[2])
    base=u/(a*a*(1+u)**3)
    assert base/125<=w<=64*base
    counts[1]+=1
    linear=values[0]+(values[1]-values[0])*(z[2]-z[0])/(z[1]-z[0])
    assert values[2]-linear==(z[2]-z[0])*(z[2]-z[1])*w
    counts[2]+=1
print('PASS',*counts,'divided differences/tail weights/interpolation')
