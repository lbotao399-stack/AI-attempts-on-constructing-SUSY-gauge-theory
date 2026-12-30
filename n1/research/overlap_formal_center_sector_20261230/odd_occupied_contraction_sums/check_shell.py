"""Integer/cyclotomic checks for the offset sums, lifts and weighted products."""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from sympy import QQ, Matrix, eye


def fourier():
    # Six differences include wraps. This mask is deliberately not smooth.
    k = QQ.cyclotomic_field(9)
    z = k.unit
    a = [k.zero]+[(z**j+1)/(z**j-1) for j in range(1, 9)]
    b = [sum(((-1)**m*comb(6,m)*a[(j+m)%9] for m in range(7)), k.zero)
         for j in range(9)]
    def ft(seq, p):
        return sum((z**((p*j)%9)*x for j, x in enumerate(seq)), k.zero)/k(9)
    for p in range(9):
        assert ft(b,p) == (z**(-p)-1)**6*ft(a,p)
    assert ft(a,1) != k.zero


def offsets(l):
    # Exact fourth convolution, then uniform residue in each of four axes.
    low = -(l//2)
    a = Counter({0: 1})
    for _ in range(4):
        b = Counter()
        for j, u in a.items():
            for k in range(low, low+l):
                b[j+k] += u
        a = b
    assert sum(a.values()) == l**4
    assert max(a) == -min(a) == 2*(l-1)
    assert all(sum(v for j, v in a.items() if j%l == r) == l**3 for r in range(l))
    assert (F(l**3,l**4))**4 == F(1,l**4)
    dist = [(2*d+1)**4-max(0,2*d-1)**4 for d in range(l//2+1)]
    assert sum(dist) == l**4
    if l == 9:
        count = Counter(max(min(j, l-j) for j in y) for y in product(range(l),repeat=4))
        assert dist == [count[j] for j in range(l//2+1)]
    n, total = 1, F()
    while n <= l:
        shell = sum(c*F(l,l+n*d)**6 for d, c in enumerate(dist))
        # Generous check of the dimensionless constants for this fixture only.
        assert shell <= 16*F(l,n)**4
        total += shell*F(n,l)**4*F(l,n)
        n *= 2
    assert total <= 32*l
    return [l, len(a), sum(dist), total.__ceil__()]


def lifted():
    # Two physical endpoints with a second image at the first. Keep its AP sign.
    m = Matrix([[1,2,0], [0,0,3]])
    u = Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    v = Matrix.diag(-1, 1, -1)
    y = Matrix([1,0,0])
    assert u.T*u == v.T*v == eye(3)
    assert (-u)*(-u.T*y) == y and v*(v.T*y) == y
    assert (m[0,0]*(-u)+m[0,1]*v)*(-u.T*y) != (m[0,0]+m[0,1])*y
    # Mixed weights 1 and L^2, with different interior types on each link.
    w = [1,81,1]
    d = Matrix([[1,-2,3],[-5,7,11],[13,17,-19]])
    e = Matrix([[1,0,-1],[2,3,-4],[5,1,0]])
    def row(a):
        return max(sum(F(abs(int(a[i,j]))*w[j],w[i]) for j in range(3)) for i in range(3))
    for x, y in ((d,e),(e.T,d.T)):
        assert row(x*y) <= row(x)*row(y)
    assert row(d) != row(d.T)
    return [str(row(d)),str(row(d.T))]


if __name__ == "__main__":
    fourier()
    print(json.dumps(dict(cyclic_differences=9,dimension=4,
                          side_boxLength_count_ceiling=[offsets(n) for n in (9,27,81,243)],
                          row_column=lifted()),
                     sort_keys=True,separators=(",",":")))
