"""Exact finite certificates for R122 anisotropic holomorphic approximation.

These are rational/finite tests of algebra and coefficient supports, not a
numerical simulation of the Wilson measure or proof of the analytic trace.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

eta, eps = F(3,40), F(1,125000)
assert 5*eps+F(7,8)*eta**2+F(106,25)*eps/eta**2 < F(11,1000)
assert F(67,10)*F(3,5)/(4*F(27,100)*F(39,10)) < F(955,1000)
assert F(45,1000)*F(27,100)>F(11,1000)
assert 36*F(11,70)**2<1
assert F(55,100)*2*(F(99,299)+F(99,299)**3/3)>F(3,8)
assert F(9,80)*5*2*(F(1,3)+F(1,81))>F(3,8)
checks=0
for i in range(1,1201):
    y=F(i,100)
    assert eta*y-y*y/7 <= F(7,4)*eta**2
    if y>=1:
        assert y>=F(2,25)*(6+y*y)
    checks+=1

# For rational sin(theta), the inverse satisfies theta z'(w)=
# cos(theta)/(1-2 sin(theta) w+w²). Check the coefficient recurrence
# for sin(k phi), phi=pi/2-theta with cos phi=sin theta rational;
# sin(k phi)/sin phi=U_{k-1}(sin theta). Thus scaled inverse
# coefficients are rational even without rational angles/theta.
formal=0
for s in [F(3,5),F(5,13),F(8,17),F(7,25),F(20,101),F(9,41)]:
    u=[F(1),2*s]
    for k in range(2,30):
        u.append(2*s*u[-1]-u[-2])
    assert u[0]==1
    for k in range(1,30):
        assert u[k]-2*s*u[k-1]+(u[k-2] if k>=2 else 0)==0
        formal+=1
    # scaled inverse polynomial Z=(theta/cos theta) z, Z(0)=0
    a=[F(0)]+[u[k-1]/k for k in range(1,13)]
    def mul(v,w):
        return [sum((v[i]*w[k-i] for i in range(k+1)),F(0)) for k in range(13)]
    powz=[F(1)]+[F(0)]*12
    for m in range(13):
        assert not any(powz[:m])
        assert powz[m]==1
        powz=mul(powz,a)
        formal+=1

# Finite multivariable coefficient-weight support/union bounds using
# unrelated rational test radii (not measurements of actual angles).
multi=0
rs=[F(1,2),F(1,7),F(1,8)]
indices=list(product(range(6),repeat=3))
weights={v:rs[0]**(2*v[0])*rs[1]**(2*v[1])*rs[2]**(2*v[2]) for v in indices}
for K,b in product(range(2,9),range(1,6)):
    good=[v for v in indices if sum(v)<=K and v[1]+v[2]<=b]
    omit=set(indices)-set(good)
    tot=sum(weights[v] for v in omit)
    g=sum(weights[v] for v in indices if sum(v)>K)
    h=sum(weights[v] for v in indices if v[1]+v[2]>b)
    assert tot<=g+h
    assert g<=F(199,100)**(-K)*F(1)/(1-F(199,100)*rs[0]**2)/(1-F(199,100)*rs[1]**2)/(1-F(199,100)*rs[2]**2)
    assert h<=F(36)**(-b)*F(1)/(1-rs[0]**2)/(1-36*rs[1]**2)/(1-36*rs[2]**2)
    for v in good:
        for m in product(*(range(j+1) for j in v)):
            assert sum(m)<=K and m[1]+m[2]<=b
            multi+=1
print(f"{checks} exact character-conversion guards; {formal} rational inverse-series checks; {multi} retained coordinate/order tests")
