"""Exact sparse localization identities; not an evaluation of Wilson gauge Haar."""
from itertools import product
from math import prod
import sympy as S
# Exact original Wilson thermal spatial-zero blocks; the link modification
# changes one supported matrix edge and preserves the temporal seam.
n=6
m=S.Rational(1,19)
def wilson(flips):
    M=S.eye(n)*(1+m)
    for j in range(n):
        # Gamma0=+1 directional block, original backward temporal AP hop.
        k=(j-1)%n
        M[j,k]-=(-1 if j==0 else 1)*flips[k]
    return M
# Adjoint of i sigma3 changes sign of both charged colors on the selected edge.
flips=[1]*n
D0=wilson(flips)
flips[3]=-1
D=wilson(flips)
V=D-D0
assert {(i,j) for i in range(n) for j in range(n) if V[i,j]!=0}=={(4,3)}
Q0=D0.inv()
Q=D.inv()
assert Q==Q0-Q0*V*Q0+Q0*V*Q*V*Q0
# Family exact singular deformation: no inverse at final m=0, but all 
# complementary entries equal the algebraically continued polynomial.
m=S.symbols("m")
D0=wilson([1]*n)
D=wilson(flips)
assert S.factor(D.det(method='domain-ge')).subs(m,0)==0
check=0
for i,j in product(range(n),repeat=2):
    # Independent polynomial cofactor via deleting a row/column.
    num=S.factor((-1)**(i+j)*D.minor_submatrix(j,i).det(method='domain-ge'))
    p0=S.factor(D0.det(method='domain-ge'))
    # One-entry Sherman Morrison formula times complete determinant.
    g0_ij=S.factor((-1)**(i+j)*D0.minor_submatrix(j,i).det(method='domain-ge')/p0)
    g0_i4=S.factor((-1)**(i+4)*D0.minor_submatrix(4,i).det(method='domain-ge')/p0)
    g0_3j=S.factor((-1)**(3+j)*D0.minor_submatrix(j,3).det(method='domain-ge')/p0)
    v=(D-D0)[4,3]
    result=S.cancel(D.det(method='domain-ge')*g0_ij-v*p0*g0_i4*g0_3j)
    assert S.cancel(num-result)==0
    assert result.subs(m,0).is_finite
    check+=1

def pairings(items):
    if not items:
        yield ()
        return
    a,*v=items
    for i,b in enumerate(v):
        for tail in pairings(v[:i]+v[i+1:]):
            yield ((a,b),)+tail
# Multigraph parity: two odd source clusters and three even surgery patches.
positions=[0,60,5,6,25,26,50,51]
blocks=[0,1,2,2,3,3,4,4]
cost=0
for p in pairings(tuple(range(len(positions)))):
    G=[set() for _ in range(5)]
    dist=0
    for i,j in p:
        if blocks[i]!=blocks[j]:
            G[blocks[i]].add(blocks[j])
            G[blocks[j]].add(blocks[i])
            dist+=abs(positions[i]-positions[j])
    reach={0}
    for _ in range(5):
        reach|=set().union(*(G[i] for i in reach))
    assert 1 in reach and dist>=60-3
    cost+=1
# Original one-step scalar/spin-diagonal forest normalization has 81
# equal-modulus coefficients 1/9 per cell. Arbitrary transports are unitary;
# use an exact sign representation to check occupancy count and saturation.
Qcell=S.Matrix([[(-1)**i*S.Rational(1,9) for i in range(81)]])
assert Qcell*Qcell.T==S.eye(1)
coarse=[]
for k in (1,3,17,44,81):
    restricted=Qcell[:, :k]
    assert restricted*restricted.T==S.Matrix([[S.Rational(k,81)]])
    coarse.append(k)
print({"actual_AP_Wilson_hop_double_resolvent":True,
       "exact_polynomial_singular_cofactor_checks":check,
       "sparse_patch_pairing_graph_checks":cost,
       "coisometry_81_offset_counts":coarse,
       "actual_near_pole_Haar_lower":False})
