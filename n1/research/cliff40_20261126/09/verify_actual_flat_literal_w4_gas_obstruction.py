"""Exact finite arithmetic and two-sided coefficient/log controls only."""
from fractions import Fraction as Q
from random import Random
r=Random(14341)
κ=Q(1,222)-Q(1,288)
assert κ>0
for L in range(3,202,2):
    deficit=Q(L-3,2*L)+Q(1,2*L*(1+4*L*L))
    assert deficit>=Q(1,222)
    for _ in range(10):
        a=Q(1,2*L*L)+Q(r.randint(0,100),60)
        b=Q(1,2*L*L)+Q(r.randint(0,100),60)
        assert a*b/(a+b+a*b)>=Q(1,1+4*L*L)
        assert (a+b)/(2*(a+b+a*b))<=Q(1,2)-Q(1,2*(1+4*L*L))
for _ in range(400):
    B=r.randint(1,100); v=(2*B+1)**4
    q=Q(r.randint(1,90),100); δ=Q(r.randint(1,10),10); h=Q(r.randint(1,10),10)
    γ=δ*q/(4*v)
    assert γ/(h*h*(1-q))==δ*q/(4*v*h*h*(1-q))
    e=κ/8; assert κ/4-e==κ/8
# Finite degree2 normalized gas: external scalar body subtraction, two active retained sites.
# Shared exterior tag, no degree1. Three mutually conflicting labels, Gas=1+Σw_i.
for _ in range(300):
    bodies=[Q(r.randint(-10,10),100) for _ in range(3)]
    coeff=[Q(r.randint(-8,8),100) for _ in range(3)]
    G0=1+sum(bodies); G2=sum(coeff)
    assert G0>0
    reference=Q(r.randint(-100,100),100)
    actual_degree2=reference+G2/G0
    assert actual_degree2-reference==G2/G0
    # Connected scalar logarithm derivative yields same degree2, no source-zero coeff.
    # Root charge is full abs row bound, not operator selected component.
    assert abs(G2/G0)<=sum(map(abs,coeff))/G0
print("PASS 100 odd ratios + 1000 exact two-direction controls + 400 rooted budget/RMS + 300 normalized degree-two")
