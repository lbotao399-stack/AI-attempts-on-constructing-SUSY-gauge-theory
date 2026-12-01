from fractions import Fraction as F

# A fixed finite test with variable positive proposal weights, signed retained
# vacuum, and actual explicit derivatives on the score and source side.
w=[F(2),F(3),F(7)]
p0=[F(-1),F(4),F(6)]
p1=[F(3),F(1),F(-2)]
dp0=[F(4),F(1),F(-3)]
dp1=[F(0),F(2),F(5)]
base=[F(11),F(-12),F(23)]
z=sum(w)
d=sum(x*y for x,y in zip(w,p0))/z
c=sum(x*y for x,y in zip(w,p1))/(d*z)
assert d>0
for common in [F(0),F(10**80),F(-10**80)]:
    score=[x+common for x in base]
    dw=[x*y for x,y in zip(w,score)]
    num=sum(w[i]*p1[i] for i in range(3))
    den=sum(w[i]*p0[i] for i in range(3))
    nump=sum(dw[i]*p1[i]+w[i]*dp1[i] for i in range(3))
    denp=sum(dw[i]*p0[i]+w[i]*dp0[i] for i in range(3))
    direct=(nump*den-num*denp)/den**2
    muS=sum(dw)/z
    centered=sum(w[i]*((dp1[i]-c*dp0[i])+(p1[i]-c*p0[i])*(score[i]-muS)) for i in range(3))/(d*z)
    assert direct==centered
    if not common: exact=centered
    assert centered==exact
print("exact derivative with signed retained vacuum and common score cancellation:",exact)
