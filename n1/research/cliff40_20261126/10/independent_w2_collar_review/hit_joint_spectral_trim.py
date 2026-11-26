"""Exact sharpness and acceptance arithmetic for first-lift spectral trimming."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def minor(s,removed):
    keep=[j for j in range(2*len(s)) if j not in removed]
    if any((2*i in keep)!=(2*i+1 in keep) for i in range(len(s))):
        return F(0)
    return prod(s[i] for i in range(len(s)) if 2*i in keep)

g=F(1,72); eps=g/2
r=4; X=F(6)
s=[eps]*r+[F(2),F(3)]
for k in range(r+1):
    maxima=max(minor(s,I) for I in combinations(range(2*len(s)),2*k))
    assert maxima==X*eps**(r-k)
    atzero=max(minor([F(0)]*r+s[r:],I)
               for I in combinations(range(2*len(s)),2*k))
    assert atzero==(0 if k<r else X)
assert eps**r/g**r==F(1,16)
print("PASS sliced Pf minors saturate X*epsilon^(4-k); k=4 still survives at exact zero")
print("verified #167 scaled receipt: g=1/72, epsilon=1/144, bare near-zero multiplier 1/16")
