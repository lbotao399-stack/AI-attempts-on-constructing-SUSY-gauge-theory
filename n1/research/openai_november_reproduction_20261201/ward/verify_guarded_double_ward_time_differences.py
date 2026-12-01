"""Exact ordered-arc power and translated-square checks; not a physical limit test."""
from fractions import Fraction as Q
from itertools import product
from math import comb

N, u = 30, 14
eigenvalues = (Q(1, 3), Q(2, 3), Q(1), Q(4, 3))
checks = 0
for i,j in product(range(4),repeat=2):
    x, y = eigenvalues[i], eigenvalues[j]
    p = x / y
    # z=signed elapsed shift on a single half; in the diagonal it is doubled.
    def amp(z):
        return x ** (u//2+z) * y ** ((N-u)//2-z)
    for k in (0,1,2,3,4):
        shifted = sum(Q((-1)**n*comb(k,n),2**k)*amp(2*n-k) for n in range(k+1))
        expect = ((1/p-p)/2)**k*amp(0)
        assert shifted == expect
        # Complete quadratic pairing includes cross-shift terms.
        expanded_square = sum(
            Q((-1)**(n+m)*comb(k,n)*comb(k,m),2**(2*k))
            *amp(2*n-k)*amp(2*m-k)
            for n,m in product(range(k+1),repeat=2))
        assert expanded_square == expect**2
        assert shifted**2 == ((1/p-p)/2)**(2*k)*amp(0)**2
        checks+=3
    # Exact macroclock identity for full native mχ+Phi in disjoint algebra.
    for c,s in product((Q(-1),Q(0),Q(3,4),Q(2)),repeat=2):
        cosh = (p+1/p)/2
        sinh = (p-1/p)/2
        core = (cosh-1)*c-sinh*s
        assert core == ((p*c+1/p*c)/2-c)-(p*s-1/p*s)/2
        assert core+sinh*s == (p-1)**2*c/(2*p)
        checks+=2
print(f'{checks} exact translation, cross-shift, and full-current clock checks')

def centered(v):
    return [(v[(i+1)%len(v)]-v[(i-1)%len(v)])/2 for i in range(len(v))]

a1 = [Q(j) for j in (0,1,0,-1)]
curvature = centered(a1)
gradient = [-x for x in centered(curvature)]
assert curvature[1] == 0
assert gradient == a1
assert gradient[1] + gradient[1] == 2
print('3 exact transverse period-four same-site coefficient obstruction checks')
