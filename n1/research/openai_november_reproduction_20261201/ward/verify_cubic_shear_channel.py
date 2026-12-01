from collections import Counter
from itertools import permutations, product

def sign(perm):
    return (-1)**sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))

sums = [0, 0, 0, 0]
for perm in permutations(range(3)):
    eta = sign(perm)
    for eps in product((-1, 1), repeat=3):
        if eps[0]*eps[1]*eps[2] != eta:
            continue
        tr = sum(eps[i] for i in range(3) if perm[i]==i)
        for i in range(3):
            j,k = [q for q in range(3) if q != i]
            assert eps[j]*eps[k] == eta*eps[i]
        v = 1 + tr  # chi(G1)^2 for either lift
        sums[0] += eta*tr*v  # G2 in T1 x G1
        sums[1] += tr*v      # G2 in T2 x G1
        sums[2] += eta*v*v   # G2 in G1^3
        sums[3] += eta*v     # G2 in G1
assert sums == [0, 24, 0, 0]
# At the ABA profile, centered curl uses delta f=(shift+ - shift-)/2.
# Quadratic shear above a homogeneous A1(x3) gives -delta²A1 in axis 2.
a = (0, 1, 0, -1)
assert tuple(2*a[i]-a[(i+2)%4]-a[(i-2)%4] for i in range(4)) == tuple(4*x for x in a)
print("PASS: 72 shear transformation entries; 4 spin multiplicities; period-four gradient")
