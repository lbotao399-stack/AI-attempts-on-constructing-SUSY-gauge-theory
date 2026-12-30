"""Exact two-law raw rank contrast, including unmatched readings."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def char(v, x):
    return (-1) ** sum((i & j).bit_count() for i, j in zip(v, x, strict=True))


def moment(fixed, x):
    return sum(min(x, Q(y, 4)) for y in fixed)


def project(w, y, labels, cut):
    freqs = list(product(range(4), repeat=len(labels)))
    numer = {}
    for h in freqs:
        xs = [z for z in states if tuple(z[i] for i in labels) == h]
        numer[h] = (sum(w[z] for z in xs), sum(w[z] * y[z] for z in xs))
    # Fourier coefficients of likelihood and unnormalized first moment.
    coeff = {}
    total = sum(w.values())
    for v in freqs:
        coeff[v] = [Q(sum(char(v, h)*numer[h][j] for h in freqs), total)
                    for j in range(2)]
    readings = {h: (Q(mass*len(freqs), total), Q(num, mass) if mass else Q(0))
                for h, (mass, num) in numer.items()}
    for j in range(2):
        for h in freqs:
            direct = Q(numer[h][j]*len(freqs), total)
            high = sum(char(v, h)*coeff[v][j] for v in freqs if sum(map(bool, v)) >= cut)
            low = Q(0)
            for k in range(cut):
                for subset in combinations(range(len(labels)), k):
                    compatible = [b for b in freqs if all(h[i] == b[i] for i in subset)]
                    subtotal = Q(sum(numer[b][j] for b in compatible)*4**k, total)
                    # Inclusion-exclusion over lower-support spectra.
                    low += (-1)**(cut-1-k)*comb(len(labels)-k-1, cut-1-k)*subtotal
            assert high + low == direct
    return coeff, readings


cases = 0
states = list(product(range(4), repeat=4))
weights = [{z: int((z[0] & 1) == t) * (1+(z[1]+2*z[3]+t*z[2]) % 5)
            for z in states} for t in (0, 1)]
for labels in ((0, 1, 3), (1, 2, 3)):
    for x in map(Q, (Q(1, 8), Q(3, 8), Q(5, 8), Q(7, 8), 1)):
        y = {z: moment(z, x) + int(z[1] == 0)*x for z in states}
        for cut in (1, 2, 3):
            (a, A), (b, B) = [project(w, y, labels, cut) for w in weights]
            overlap = Q(sum(A[h][0]*B[h][0]*(A[h][1]-B[h][1]) for h in A), len(A))
            delta = lambda v: a[v][1]*b[v][0]-a[v][0]*b[v][1]
            low = sum(delta(v) for v in a if 0 < sum(map(bool, v)) < cut)
            tail = sum(delta(v) for v in a if sum(map(bool, v)) >= cut)
            assert overlap-low-tail == delta((0, 0, 0))
            cases += 1
print("Raw Walsh projection and crossed contrast", cases)
