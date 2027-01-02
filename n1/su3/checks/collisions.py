"""Order of the diagonal lift and exponents in the physical norms."""
from fractions import Fraction as F
from itertools import product
from math import comb
import sympy as sp

alpha, nu, gamma = F(2,5), F(19,20), F(1,25)
assert 4-4*nu-2*alpha-gamma == -F(16,25)
assert 1-nu-2*alpha == -F(3,4)
assert F(1,2)-2*alpha == -F(3,10)
assert 1-3*alpha == -F(1,5)
assert 1-F(1,100)-2*alpha-2*gamma == F(11,100)
for k in range(1,8):
    assert sum(1 for orders in product(range(5), repeat=k) if sum(orders)==4) == comb(k+3,4)
# Noncommuting child averages in a neutral sector. The return identity
# also checks the minus on regenerated sources and the single cell volume.
for L in [3,9]:
    M = [sp.Matrix([[1, j%2],[1-j%2,1]]) / L**3 for j in range(8)]
    z = [sp.Matrix([2*j-3,j*j+4]) for j in range(8)]
    v = [sp.zeros(2,1)]
    for j,m in enumerate(M):
        v.append(m.inv()*(v[-1]-z[j])/L**4)
        assert L**4*m*v[j+1]+z[j] == v[j]
        C = sp.eye(2)
        rebuilt = sp.zeros(2,1)
        for t in reversed(range(j+1)):
            C = C * M[t].inv()
            rebuilt -= C*z[t]/L**(4*(j+1-t))
        assert rebuilt == v[j+1]
print("diagonal lifts, ordered matrix products and spatial tail 16/25 OK")
