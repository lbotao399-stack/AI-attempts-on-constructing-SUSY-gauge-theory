"""Exact rational checks for the two-arc spectral frame formula."""
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random

rng = Random(52)
checks = 0
# Equivalently lambda_i^N carries the Boltzmann factor; all tests are rational.
for dimension in range(2, 7):
    for _ in range(24):
        lam = [Q(rng.randint(1, 9), 10) for i in range(dimension)]
        permutation = list(range(dimension))
        rng.shuffle(permutation)
        inverse = {a: b for a, b in zip(permutation[::2], permutation[1::2])}
        inverse.update({a: b for b, a in list(inverse.items())})
        for i in range(dimension):
            inverse.setdefault(i, i)
        N = 12
        Z = sum(t**N for t in lam)
        for u in (1, 3, 6, 9, 11):
            lhs = rhs = total = Q(0)
            for i,j in inverse.items():
                x,y=lam[i],lam[j]
                lhs += x**(N-u)*y**u/Z
                q = (x**N+y**N)/(2*Z)
                r = min(x,y)/max(x,y)
                kernel = (r**u+r**(N-u))/(1+r**N)
                rhs += q*kernel
                total += q
                a = min(u, N-u)
                assert r**a/2 <= kernel <= min(1, 2*r**a)
                checks += 1
            assert lhs == rhs and total == 1
            checks += 2

# Signed permutations have entry covariance delta_ac delta_bd/d.
for d in (2, 3, 4):
    perms = list(permutations(range(d)))
    signs = list(product((-1,1), repeat=d))
    count = len(perms)*len(signs)
    for a,b,c,e in product(range(d), repeat=4):
        num = sum(s[a]*s[c]*(p[a]==b)*(p[c]==e) for p in perms for s in signs)
        assert Q(num,count) == (Q(1,d) if a==c and b==e else 0)
        checks += 1
assert sum(w*w for w in (1,1j,-1,-1j)) == 0
print(f"{checks+1} exact spectral, tail and frame covariance checks passed")
