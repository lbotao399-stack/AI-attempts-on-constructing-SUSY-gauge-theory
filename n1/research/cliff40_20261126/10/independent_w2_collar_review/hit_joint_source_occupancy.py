"""Exact source-overlap profile and cofactor at a four-dimensional low subspace."""
from fractions import Fraction as F

def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            r[i+j]+=x*y
    return r

def profile(lam):
    p=[F(1)]
    for x in lam:
        p=mul(p,[1-x,x])
    return p
# e0,e1 are low and paired. Remaining orthonormal legs have amplitudes
# 3/5 in the second low pair and 4/5 in one high pair (distinct coordinates).
p=profile([F(1),F(1),F(9,25),F(9,25)])
assert p==[0,0,F(256,625),F(288,625),F(81,625)] and sum(p)==1
# In canonical skew pairs (eps,eps,2,3), only complete-pair source deletions survive.
# Moving complete pairs through one another preserves the sign.
eps=F(1,144); Xi=F(6)
overlap=F(9,25)
v=overlap*Xi+(1-overlap)*eps*3
assert v==F(163,75)
assert v/Xi==overlap+(1-overlap)*eps/2
exact_zero=overlap*Xi
assert exact_zero==F(54,25)
# Same number of legs, now all of the second source pair on a high pair:
# actual coefficient at eps=0 is zero despite k=r.
assert profile([F(1),F(1),F(0),F(0)])==[0,0,1,0,0]
print("PASS occupancy fractions for 2,3,4 low legs:",p[2:])
print("PASS exact cofactor at epsilon=1/144:",v,"normalized high product:",v/Xi)
print("PASS same 4-source degree, low-complete overlap gives 54/25 at zero; absent overlap gives zero")

# This case would fail if one chose the right-singular source projector.
import sympy as sp
cc, ss = sp.Rational(3,5), sp.Rational(4,5)
U = sp.eye(4); U[0,0] = U[2,2] = cc; U[0,2] = U[2,0] = sp.I*ss
P = sp.diag(1,1,0,0)
K0 = sp.diag(sp.Matrix([[0,1],[-1,0]]),sp.Matrix([[0,3],[-3,0]]))
S = sp.conjugate(U)*K0*U.conjugate().T
assert U.H*U == sp.eye(4) and U.T*S*U == K0
Pleft = sp.conjugate(U)*P*U.T
Pright = U*P*U.H
q = sp.conjugate(U)[:,0]
assert Pleft*q == q and Pright*q != q
assert S*S.H*Pleft == Pleft and S.H*S*Pright == Pright
assert U.T*q == sp.eye(4)[:,0] and U.H*q != sp.eye(4)[:,0]
print('Exact complex congruence: column source uses transpose and left singular projector.')
