"""Check the AP single-link derivative, clover Clifford product and test moments."""
import sympy as s
from mixing import gamma, chi, C, I, planes
from itertools import permutations

X = 3*s.eye(4) + I*sum(gamma, s.zeros(4))
dD12 = -I*(-13*s.eye(4) + 3*X)/(52*s.sqrt(13))
assert s.simplify(-(C*dD12)[0,2]/16 - 3*(1-I)/(832*s.sqrt(13))) == 0
for g in gamma:
    assert (C*g).T == C*g
    assert (I*chi*g).T*C*(I*chi*g) == C
F = s.zeros(4)
for i, j in planes:
    F[i,j] = s.Symbol(f"f{i}{j}")
    F[j,i] = -F[i,j]
T = sum((gamma[i]*gamma[j]*F[i,j] for i,j in planes), s.zeros(4))
E = sum(F[i,j]**2 for i,j in planes)
P = sum(s.LeviCivita(i,j,k,l)*F[i,j]*F[k,l] for i,j,k,l in permutations(range(4)))
assert (T*T + E*s.eye(4)-P*chi/4).applyfunc(s.expand) == s.zeros(4)
assert T.T*C == -C*T
gram = s.Matrix(5,5,lambda i,j: (1+(-1)**(i+j))/(2**(i+j+1)*(i+j+1)))
rho = gram.inv()[:,0]
assert gram*rho == s.eye(5)[:,0]
print("OK | AP derivative, clover contact, spin reflection, moment coefficients", list(rho))
