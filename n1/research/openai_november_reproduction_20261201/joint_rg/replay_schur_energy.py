"""Exact linear-algebra control of the first-shell energy identity.

This checks only the Schur identity, not the interacting expectation
or its Gaussian asymptotics.
"""
from itertools import product
import sympy as sp

count = 0
for k, offset, inv_c, n in product(range(1, 5), range(3), [sp.Rational(2), sp.Rational(3, 2)], [3, 4]):
    T = sp.Matrix(3, n, lambda i, j: sp.Rational((2*i+3*j+k) % 7-3, 5))
    S = sp.Matrix(n, n, lambda i,j: sp.Rational((3*i+2*j+offset) % 5-2, 7))
    D = T.T*T/2 + (S-S.T)
    B = sp.Matrix(n, n, lambda i,j: (1+k)*int(i==j) + sp.Rational((i+2*j+offset)%3, 20))
    M = D+inv_c*B.T*B
    chi = sp.Matrix([sp.Rational((j+2*k)%5-2, 3) for j in range(n)])
    psi = M.inv() * (inv_c*B.T*chi)
    blocked = inv_c*(chi-B*psi)
    left = (chi.T*blocked)[0]
    right = ((T*psi).dot(T*psi))/2 + inv_c*(chi-B*psi).dot(chi-B*psi)
    assert left == right and right >= 0
    count += 1
print(f"{count} exact nonsymmetric Schur energy controls")
