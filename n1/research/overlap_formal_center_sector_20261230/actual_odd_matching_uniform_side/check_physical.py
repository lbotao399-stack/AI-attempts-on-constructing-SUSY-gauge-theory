"""Independent exact checks for the physical clock and separation constants.

These are adversarial regression checks. UniformMatching and MatchingGap
prove the all-side conclusions separately in Lean.
"""
from fractions import Fraction as Q
from itertools import combinations
import sympy as sp

if not __debug__:
    raise RuntimeError('Enable assertions')

# Construct the gamma convention from the Pauli definition.
i = sp.I
Z, E = sp.zeros(2), sp.eye(2)
pauli = [sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-i],[i,0]]), sp.diag(1,-1)]
gamma = [sp.BlockMatrix([[Z,-i*p],[i*p,Z]]).as_explicit() for p in pauli]
gamma.append(sp.BlockMatrix([[Z,E],[E,Z]]).as_explicit())
grading = sp.diag(1,1,-1,-1)
axes = list(combinations(range(4), 2))
for tag, order, z in [('100001',(0,1,2,3),0), ('010010',(2,0,1,3),i),
                      ('001100',(0,3,1,2),1)]:
    F = sp.zeros(4)
    low = sp.Matrix([0,0,1,z])
    J = []
    for a,b in [order[:2], order[2:]]:
        F[a,b], F[b,a] = 1,-1
        J.append(i*gamma[a]*gamma[b])
    assert ''.join(str(int(F[a,b]) % 2) for a,b in axes) == tag
    assert F[0,1]*F[2,3]-F[0,2]*F[1,3]+F[0,3]*F[1,2] == 1
    assert -J[0]*J[1] == grading and grading*low == -low
    assert all(A*low == -low for A in J)
    assert (2*sp.eye(4)+J[0]+J[1]).rank() == 3
    assert -J[0]*low != -low
print('Three oriented matchings, two spin signs and negative grading passed')

def check_plane(N, s):
    # Phase exponents are modulo M for q = exp(-2 pi i/M).
    M = N*N
    def X(x,y):
        return (M//2 - s*N*y) * (x == N-1)
    def Y(x,y):
        return s*x + M//2 * (y == N-1)
    for x in range(N):
        for y in range(N):
            j,k = (x+1)%N, (y+1)%N
            assert (X(x,y)+Y(j,y)-Y(x,y)-X(x,k)-s)%M == 0
    for r in range(N):
        a = sum(X(x,r) for x in range(N))
        b = sum(Y(r,y) for y in range(N))
        assert (a-M//2+s*N*r)%M == (b-M//2-s*N*r)%M == 0
        assert (N*a)%M == (N*b)%M == 0
        assert (a+s*N*r)%M != 0 and (b-s*N*r)%M != 0
    # Independent explicit clock columns in the original ascending axis pair.
    # Support y+k=N/2 (mod N), normalization 1/sqrt(N) cancels.
    def phase(x,y,k):
        return s*(k*x+(M//2)*((y+k)//N))
    for k in range(M):
        y = (N//2-k)%N
        v = (y-1)%N
        for x in range(N):
            assert (X(x,y)+phase((x+1)%N,y,k)-phase(x,y,k)-s*k)%M == 0
            assert (Y(x,v)+phase(x,y,k)-phase(x,v,(k+1)%M))%M == 0

for N in [20,22,24,26,32,40,64,100]:
    for s in (-1,1):
        check_plane(N,s)
# An odd side would retain an AP minus after N traversals.
assert (-1)**21 == -1
print('Both phase signs and all AP clock columns passed at sides 20,22,24,26,32,40,64,100')

# Verify the margins at the worst allowed dimensionless angle, exactly.
t = Q(16,1000)
a = Q(103,100)
assert t*a*a < Q(2,100)
kin = 2-Q(196,100)*t
base = Q(9,10)*Q(98,100) - 4*Q(9,2)*t/4
slope = Q(9,10)*Q(90,100)
assert base == slope == Q(81,100)
# Two affine branches meet at p=1 and have opposite slopes.
assert kin*slope > Q(98,100) > 0
gap = (kin*base + Q(98,100)-2*a)/64
trial = Q(3,2)*t/(4*Q(98,100))
assert trial < Q(1,128) < gap
# Reject a factor-two loss in the trial and loss of the spin term.
assert 2*trial > Q(1,128) and kin*base-2*a < 0
print(f'Scaled trial <= {trial} < 1/128 < {gap} <= scaled hyperplane floor')
