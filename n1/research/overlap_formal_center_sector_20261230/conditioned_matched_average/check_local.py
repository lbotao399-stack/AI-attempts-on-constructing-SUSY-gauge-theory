"""Finite raw-rank tests of the conditional and modal identities.

These illustrative finite tilts do not estimate the physical integrals.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def avg(p):
    return sum(p, Q(0))/len(p)


def score(x, side):
    return Q((sum(x)+1)**2+int(x[0] == side),5)


def test_suffix(q,d):
    # One fixed pair of histories and a reserve of d independent ranks
    # before tilting. Distinct densities include missing conditional bins.
    fields = list(product(range(q), repeat=d))
    def weight(x, side):
        return (1+(sum(x)+side+x[1]*x[0]+3*x[-1])%7)*int(x[0] != side)
    masses = [sum(weight(x,j) for x in fields) for j in (0,1)]
    means = [sum(weight(x,j)*score(x,j) for x in fields)/masses[j]
             for j in (0,1)]
    totals = 0
    for ell in range(1,d+1):
        costs = []
        for S in combinations(range(d),ell):
            labels = list(product(range(q),repeat=ell))
            p = [Counter(), Counter()]
            y = [Counter(), Counter()]
            for x in fields:
                h = tuple(x[i] for i in S)
                for j in (0,1):
                    v = Q(q**ell*weight(x,j),masses[j])
                    p[j][h] += v
                    y[j][h] += v*(score(x,j)-means[j])
            for j in (0,1):
                assert avg([p[j][h] for h in labels]) == 1
                assert sum(y[j].values()) == 0
            chi = [avg([(p[j][h]-1)**2 for h in labels]) for j in (0,1)]
            gamma = avg([p[0][h]*p[1][h] for h in labels])
            dev = avg([y[0][h]*p[1][h] for h in labels])
            ab = avg([abs(y[0][h])*p[1][h] for h in labels])
            second = avg([y[0][h]**2 for h in labels])
            assert dev == avg([y[0][h]*(p[1][h]-1) for h in labels])
            costs.append([*chi,abs(gamma-1),abs(dev),ab,second])
            totals += 1
        a,b,c,g,h,i = map(avg,zip(*costs))
        assert c*c <= a*b and g*g <= i*b and h*h <= i*(1+b)
    return totals


def modal(d,m):
    # Two uniform binary populations after the common empirical
    # restriction K=d/2. The common mode has probability >=1/(d+1).
    assert m <= d//2
    total = comb(d,d//2)
    assert Q(total,2**d) >= Q(1,d+1)
    pi = [Q(comb(m,k)*comb(d-m,d//2-k),total) for k in range(m+1)]
    assert sum(pi) == 1
    # Conditional on the exterior, the required count k is fixed.
    support = sum(z*z for z in pi)
    mean = sum(z*z*Q(2**m,comb(m,k)) for k,z in enumerate(pi))
    second = sum(z*z*Q(2**m,comb(m,k))**2 for k,z in enumerate(pi))
    assert second*support >= mean**2
    assert support <= max(pi) and mean >= 1
    # Independent check from the agreement count J in a whole pair.
    # Fix the first population and count the shared ones in the second.
    match = sum(Q(comb(d//2,h)**2,total)*Q(2**m*comb(2*h,m),comb(d,m))
                for h in range(d//2+1))
    assert mean == match
    return support, mean, second/mean**2


n = sum(test_suffix(q,d) for q,d in [(2,5),(4,4)])
print("Raw conditional Cauchy and centered identities",n)
cases = 0
for d in [8,16,32,64,128,256]:
    for m in range(1,min(d//2,18)+1):
        modal(d,m)
        cases += 1
print("Modal and exterior hypergeometric identities",cases)

# Binomial and three-valued modular supports.
def modular(m, h):
    # X and Y have independent, uniform binary labels. Reveal their
    # two sample-count residues (equivalently full residues and
    # unsampled links). Conditional equality has a simple likelihood.
    hist = Counter()
    differences = Counter()
    for i in range(m+1):
        hist[i % h] += comb(m,i)
    for j in range(-m,m+1):
        differences[j % h] += comb(2*m,m+j)
    support = sum(Q(v,2**m)**2 for v in hist.values())
    assert support == Q(differences[0],4**m)
    assert sum(differences.values()) == 4**m
    # On a feasible residue pair the conditional likelihood relative
    # to unbiased matching is 2^m / count for their common residue.
    assert sum(Q(v,2**m)**2*Q(2**m,v) for v in hist.values()) == 1
    second = sum(Q(v,2**m)**2*Q(2**m,v)**2 for v in hist.values())
    assert second == len(hist) and second*support >= 1


for m,h in product(range(1,65),range(2,19)):
    modular(m,h)
print("Residue and conditional overlap identities",64*17)
