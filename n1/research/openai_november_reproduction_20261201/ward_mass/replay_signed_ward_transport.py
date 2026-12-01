"""Rational exact tests of the original W-relative chart and Euler cancellation."""
from fractions import Fraction as F
from itertools import product

add=lambda a,b:tuple(x+y for x,y in zip(a,b))
scale=lambda s,v:tuple(s*x for x in v)
det=lambda a,b:a[0]*b[1]-a[1]*b[0]

cols=((F(1),F(0)),(F(1),F(2)),(F(-2,5),F(3)),(F(4,3),F(-6,5)))
tests=0
for c,t,u,mu,b in product(cols,cols,cols,(F(0),F(1,19),F(-3,7)),(F(1),F(-2),F(3,5))):
    W=det(c,u); D=det(c,t)
    if W<=0 or not D:continue
    s=add(u,scale(-2,t)); P=det(t,s)
    r=add(add(u,scale(mu,c)),scale(-b,t))
    ec=det(c,r)/W; et=det(t,r)/W
    A=-det(c,s)/D
    assert W==(2-A)*D
    assert D==W*(1-ec)/b
    assert P/D==mu+b*et/(1-ec)
    assert 2*P/W==2*(P/D)/(2-A)==2*mu*(1-ec)/b+2*et
    tests+=1

# Exact nilpotent Berezin coefficient projection: the Euler term kills precisely
# the selected top coefficient regardless of source-dependent coefficient.
checks=0
for D in (2,4,6,12,24):
    for k in range(D+1):
        for zr in (F(-2,5),F(0),F(5,7)):
            num=zr*(D-k)/2
            top_projection=num if k==D else 0
            assert top_projection==0
            if k != D and zr: assert num!=0
            checks+=1
for N in (36,72,144):
    c,t,u=(F(1),F(0)), (F(0),F(1,N*N)),(F(-1),F(1))
    assert N*2*det(t,u)/det(c,u)==F(2,N)
    assert det(t,u)/det(c,t)==1
print(tests,'exact signed-Ward W-relative determinant identities;',checks,'Berezin degree controls; 3 scale negative controls')
