#!/usr/bin/env python3
"""Reviewer-only exact trace replay of the root-authored P01 construction.
Auxiliary finite transfer/CAR algebra only; no Wilson-measure claim.
"""
from fractions import Fraction as F
from pathlib import Path
import json

def mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n))
             for j in range(n)] for i in range(n)]

def diag(values):
    return [[v if i == j else F(0) for j in range(len(values))]
            for i, v in enumerate(values)]

def transpose(A):
    return [list(row) for row in zip(*A)]

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def subtract(A, B):
    return [[x - y for x, y in zip(ar, br)] for ar, br in zip(A, B)]

def add(A, B):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(A, B)]

def scale(A, z):
    return [[z*x for x in row] for row in A]

def mark(a, c):
    return [[0, 0, a, c], [0, 0, -c, a],
            [a, -c, 0, 0], [c, a, 0, 0]]

x = F(1, 2)
eigenvalues = [F(1), x*x, x, x**3]
T = diag(eigenvalues)
I = diag([F(1)] * 4)
parity = diag([1, 1, -1, -1])
JB = mark(F(1), F(0))
JK = mark(F(0), F(1))
MB = mul(mul(T, JB), T)
assert add(mul(JB, JK), mul(JK, JB)) == scale(I, 0)
records = []
for t in [12, 13, 16, 24]:
    N = 3*t
    Z = sum(v**N for v in eigenvalues)
    def H(X, Y, separation):
        left = diag([v**(separation-2) for v in eigenvalues])
        right = diag([v**(N-separation-2) for v in eigenvalues])
        return trace(mul(mul(mul(transpose(X), left), Y), right))/(N**3*Z)
    def Q(X, Y):
        return (H(X, Y, t-1)-H(X, Y, t+1))/2
    y = x**t
    cases = [
        ("fixed", F(3, 5), F(4, 5)),
        ("orthogonal", F(0), F(1)),
        ("moving", 2*y/(1+y*y), (1-y*y)/(1+y*y)),
    ]
    qn = F(3, 4)*(y-y**2+y**7-y**8)
    qf = F(63, 16)*(y**3-y**6)+F(3, 4)*(y**4-y**5)
    assert qf/qn == y*y*(21+25*y+21*y*y)/(4*(1+y**6))
    for name, a, c in cases:
        J = mark(a, c)
        M = mul(mul(T, J), T)
        E = subtract(M, MB)
        assert mul(J, J) == I == mul(JB, JB)
        assert mul(mul(parity, J), parity) == scale(J, -1)
        assert add(mul(J, JB), mul(JB, J)) == scale(I, 2*a)
        for i in range(4):
            for j in range(4):
                if M[i][j] or MB[i][j]:
                    ratio = max(eigenvalues[i], eigenvalues[j])/min(eigenvalues[i], eigenvalues[j])
                    assert 2 <= ratio <= 8  # fixed band [log 2, log 8]
        G, B, R = Q(M, M), Q(MB, MB), Q(E, M)
        A, C, Cother = Q(E, E), Q(E, MB), Q(MB, E)
        assert Cother == C != 0
        assert G == A+B+C+Cother
        assert R == A+C == G-Q(M, MB)
        normalization = N**3*Z
        assert B*normalization == qn
        assert G*normalization == a*a*qn+c*c*qf
        assert Q(M, MB)*normalization == a*qn
        assert (A*B-C*C)*normalization**2 == c*c*qn*qf > 0
        assert (R/G == 1) if name == "orthogonal" else R < 0
        # Four complete identical outputs and all N^3 momentum blocks:
        # multiplying every readout by the common factor leaves ratios intact.
        # The momentum factor also appears in the exact partition.
        output_factor, momentum_count = 4, N**3
        full_G = output_factor*momentum_count*G/momentum_count
        full_B = output_factor*momentum_count*B/momentum_count
        full_R = output_factor*momentum_count*R/momentum_count
        assert full_B/full_G == B/G
        assert full_R/full_G == R/G
        records.append({
            "t": t, "family": name, "rho": str(B/G),
            "R_over_G": str(R/G), "both_mixed_terms_nonzero": True,
            "strict_gram": True, "fixed_band": True,
        })
result = {
    "reviewer": "/root/scope_review",
    "review_type": "distinct internal AI review, not human or formal certification",
    "method": "independent matrix-product traces at t-1 and t+1",
    "normalization": "N^3 Tr(T^N)",
    "records": records,
    "physical_Wilson_claim": False,
}
print(json.dumps(result, indent=2))
