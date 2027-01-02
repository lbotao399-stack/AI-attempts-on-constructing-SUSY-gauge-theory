"""Signed mass pair, sixfold characters, and absolute refit radii."""
from fractions import Fraction as Q
from itertools import combinations, product
import numpy as np
from finite import gamma, chir, close

J = np.array([[0., 1.], [-1., 0.]])
T = chir @ (gamma[0]-gamma[1])/np.sqrt(2)
for m in [T[:2, 2:], T[2:, :2]]:
    close(m @ J @ m.T, J)
    close(np.linalg.det(m), 1.)
for i in range(4):
    close(T @ gamma[i] @ T.conj().T, gamma[[1,0,2,3][i]])
# Charges live on the spin coordinates after the colour contraction.
q = [1,1,-1,-1]
pairs = [(q[i]+q[j])%6 for i,j in combinations(range(4),2)]
assert sorted(pairs) == [0,0,0,0,2,4]
assert 2 != (-2)%6 and 2*2%6 == (-2)%6 and 3*2%6 == 0
# No assumption of parity for nonlinear charged response.
for L,N in product([3,9,27],range(1,12)):
    a0 = Q(1,32*27)
    a = a0/L**N
    step = [Q(1+Q((i*7)%9-4,16), L**3) for i in range(N)]
    c = [Q(1)]
    for t in step:
        c.append(c[-1]/t)
    b = a0*c[-1]/L**(4*N)
    assert b/a >= Q(1,2**N)
    raw = b
    for s in reversed(range(N)):
        raw *= L**4*step[s]
        assert raw == a0*c[s]/L**(4*s)
    assert raw == a0
    for eta,K in product([Q(1,4), Q(1,2**51)], [64,2**256]):
        R = Q(1,7)
        R1 = min(R/2,R*eta**2/(4*K))
        R2 = min(R1/2,a*eta**3*R1**2/(8*K**2*2**N))
        assert 2*K*R1/R <= eta**2/2
        assert 4*K*R2/(a*eta**2*R1**2) <= Q(1,2**N)*eta/(2*K)
print("axis exchange, Z6 pair and resonances, cell volume and refit radii OK")
momenta = set(product((-1, 1), repeat=4))
for axis in range(4):
    assert {tuple(-p if j == axis else p for j,p in enumerate(e)) for e in momenta} == momenta
for j,i in product(range(5),range(9)):
    rho0 = Q(1,128)
    d = 3**i
    a = Q(1,32*3**(7+j))
    for r in [rho0, 2*rho0, d*rho0]:
        assert r/d <= 2*rho0 and a/r <= Q(1,16)
        assert Q(3,4)*r-a > 0 and Q(5,4)*r+a < d/2
        assert abs(round(r/a)*a-r)<r/4
    for e in momenta:
        assert all(p*d*3**j % 2 == 1 for p in e)
print("all sixteen AP modes, two fixed radii and period-scaled calibration OK")
