"""Exact noncommuting p=2 checks of the rooted signed-normalizer bound."""
import sympy as S
from itertools import product
from random import Random
rand=Random(20261201)
Q=S.Rational
for λ,q,u in product((Q(1,3),Q(2,3),Q(5,7)),
                       ((3,4,5),(5,12,13)),(1,2,3,4)):
    T=S.diag(1,λ); N=8; a=2;b=4
    z=S.trace(T**N)
    i,j,k=q
    v=S.Matrix([Q(i,k),Q(j,k)])
    P=v*v.T * Q(u,4)
    omega=S.trace(P*T**N)/z
    Vs=[S.Matrix(2,2,lambda i,j:rand.randrange(-3,4)+S.I*rand.randrange(-2,3))
        for _ in range(3)]
    ram=[]; X=[T**a*V*T**(b//2) for V in Vs]
    V=Vs[0]+(1+S.I)*Vs[1]-2*Vs[2]
    Y=T**a*V*T**(b//2)
    A=Y*Y.conjugate().T
    Sv=S.expand(S.trace(A))/z
    assert Sv>0
    e=S.expand(S.trace(P*A))/z/Sv
    # R_2^2 = ||V T^{b/2}||_4^4 /(Z S_V^2).
    Z=V*T**(b//2)
    Rp2=S.expand(S.trace((Z*Z.conjugate().T)**2))/(z*Sv**2)
    assert 0<=e<=1 and S.expand(e**2-omega*Rp2)<=0
    for U in X:
        for W in X:
            GP=S.trace(U.conjugate().T*P*W)/z
            D1=S.trace(U.conjugate().T*P*U)/z
            D2=S.trace(W.conjugate().T*P*W)/z
            assert S.expand(GP*S.conjugate(GP)-D1*D2)<=0
print("Pass: 24 exact noncommuting rooted p=2 checks and 216 cutoff Gram inequalities.")
# Intrinsic zero-collar case: P and V share their gauge fiber decomposition,
# while the positive thermal transfer itself deliberately does not.
T=S.Matrix([[3,1],[1,2]])
rho=T**4/S.trace(T**4)
P=S.diag(0,1)
B=S.diag(Q(1,2),Q(7,2))
V=S.diag(1,2)
S_v=S.trace(rho*V.T*V)
assert S.trace(P*V*rho*V.T)==S.trace(rho*P*V.T*V)
assert P*T!=T*P
for m in range(7):
    assert S.trace(P*V*rho*V.T)/S_v <= S.trace(rho*(S.eye(2)+B)**(m+1))/(3**m*S_v)
print("Seven exact zero-collar same-slice moment checks pass.")
