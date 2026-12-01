#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product, combinations

# Exact integer Clifford structure constants multiplied by Gaussian phases.
def prod1(a, b):
    swaps = sum((b & ((1 << i) - 1)).bit_count()
                for i in range(6) if a >> i & 1)
    return a ^ b, (-1)**swaps

def mult(A, B):
    D = {}
    for a, va in A.items():
        for b, vb in B.items():
            d, sign = prod1(a, b)
            D[d] = D.get(d, 0) + sign * va * vb
    return {d: v for d, v in D.items() if v}

def shift(A, x):
    D = dict(A)
    for m, c in x.items():
        D[m] = D.get(m, 0) + c
    return {d: v for d, v in D.items() if v}

def adj(A):
    return {m: c.conjugate()*(-1)**(m.bit_count()*(m.bit_count()-1)//2)
            for m, c in A.items()}

g = [{1 << k: 1} for k in range(3)]
h = [{1 << (k+3): 1} for k in range(3)]
I = {0: 1}
F = [mult({1 << (a+3): 1j}, g[a]) for a in range(3)]
W = mult(mult({1: 1j}, g[1]), g[2])
assert adj(W) == W and mult(W, W) == I
tests = 2
S = {}
for a, b, j in [(0,1,2),(1,2,0),(2,0,1)]:
    # Direct derivative of cyclic top product, divided by sqrt(w(1-w)).
    D1 = mult(mult({1 << (b+3): 1j}, g[b]), g[j])
    D2 = mult(mult({1 << a: -1j}, h[a]), g[j])
    D = shift(D1, D2)
    assert D == mult(shift(F[a], F[b]), g[j])
    assert D == adj(D)
    assert shift(mult(D, W), mult(W, D)) == {}
    S = shift(S, mult(D, D))
    tests += 3
rhs = {0: 6}
for a,b in combinations(range(3),2):
    P = mult(F[a],F[b])
    assert mult(F[a],F[a]) == I and mult(F[b],F[b]) == I
    assert P == mult(F[b],F[a]) == adj(P)
    rhs = shift(rhs, {k: 2*v for k,v in P.items()})
    tests += 3
assert S == rhs
assert shift(shift(mult(S,S), {k: -16*v for k,v in S.items()}), {0:48}) == {}
tests += 2
for signs in product((-1,1),repeat=3):
    assert sum((signs[j]+signs[(j+1)%3])**2 for j in range(3)) in (4,12)
    tests += 1
for n in range(2,33):
    p = [Q(x, n*(n+1)//2) for x in range(1,n+1)]
    for q in (p,[Q(1,n)]*n):
        cuts = [sum(q[k:]) for k in range(1,n)]
        assert sum(2*w*(1-w) for w in cuts) == sum(
            q[x]*q[y]*abs(x-y) for x in range(n) for y in range(n))
        tests += 1
    if n%2==0:
        assert Q(sum(min(j,n-j) for j in range(n)),n) == Q(n,4)
        tests += 1
print(f"PASS: {tests} exact Clifford and weighted cut-distance checks")
