"""Independent exact finite checks for the electric/auxiliary energy moment review."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
nclass = nedge = njensen = 0
# All orientations and spanning residues, even or odd L; inactive coordinates impose no cut.
for L in range(3, 32):
    for i,j in combinations(range(4),2):
        for x,y in product(range(L), repeat=2):
            ok = [r for r in range(3) if (x-r)%L != L-1 and (y-r)%L != L-1]
            assert ok
            nclass += 1
units = [(F(1),F(0)),(F(-1),F(0)),(F(0),F(1)),(F(0),F(-1)),(F(3,5),F(4,5)),(F(-3,5),F(4,5)),(F(5,13),F(12,13))]
dot = lambda a,b:sum(x*y for x,y in zip(a,b))
# Rational means realized by symmetric ensembles on S^3 (restricted to an embedded plane).
# Independent direct squared-distance bound from the mean rather than a good/bad guard.
for m,v,T in product(units,repeat=3):
    for t in (F(0),F(7,81),F(3,5),F(80,81),F(1)):
        M=tuple(t*x for x in m)
        X=t-dot(M,v)
        A=1-dot(M,T)
        I=1-dot(v,T)
        assert I <= sum((v[a]-M[a])**2+(T[a]-M[a])**2 for a in range(2)) == 2*X+2*A-2*t*(1-t)
        assert I <= 2*X + 4*A
        nedge += 1
# Exact class-Hölder for uniform rational laws and degenerate classes (squared operation only).
for x,y,u,v in product(range(1,9), repeat=4):
    assert (x*u+y*v)**2 <= (x*x+y*y)*(u*u+v*v)
    njensen += 1
assert F(1134,81)==14 and 45+6*20*14==1725 and 9+4*81*18==5841
print(f"PASS {nclass} three-grid face residues, {nedge} all-history chord/noise examples, {njensen} finite positive-Hölder controls")
