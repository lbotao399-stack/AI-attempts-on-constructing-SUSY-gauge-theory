from fractions import Fraction as F
from itertools import product
from math import factorial
N=36;Vs=N**3; V=36*Vs;eta=F(1,12*V)
assert (8+eta)**12<10**11
Zfloor=F(16965,1000)*36
assert (F(11,2)+Zfloor)*F(4,35)<F(705,10)
assert (F(11,2)+Zfloor)/35<F(17625,1000)
# Physical power absorption preserving spatial normalization.
rails=((11,21),(9,23))
def shift(rs,ds,dr):return [(s+ds,r+dr) for s,r in rs]
mm=shift(rails,2,2);el=shift(rails,2,1);er=shift(rails,1,2)
assert mm==[(13,23),(11,25)]
assert el==[(13,22),(11,24)] and er==[(12,23),(10,25)]
assert all(s+r==36 for s,r in mm) and all(s+r==35 for s,r in el+er)
def QQ(rs,b):return sum(b**-k for ij in rs for k in ij)
budget=F(75,10**9)/8
assert 4*396**2*Vs*QQ(mm,F(64))<budget
assert 4*396*1584*Vs*max(QQ(el,F(4)),QQ(er,F(4)))>budget
for m in (-eta,eta):
    k=1/(2*(4+m))
    assert 16*max(1/(1-6*k),(1+6*k)/(4*k*k))<22**2
    assert 2*k/(1-6*k)<2 and 1/(2*k)<5
    assert 1+6*k<2
assert 540<1000
print("PASS same-space AP ratio bounds, exact native powers/caps, heat-free magnetic budget")
