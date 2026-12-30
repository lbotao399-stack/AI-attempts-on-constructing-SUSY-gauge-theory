"""Exact Clifford current Gram and separated reflected divergence diagnostic."""
from itertools import combinations
import sympy as s
I=s.I
p1=s.Matrix([[0,1],[1,0]])
p2=s.Matrix([[0,-I],[I,0]])
p3=s.diag(1,-1)
# Hermitian Euclidean gamma matrices. Basis convention: gamma4 off-diagonal identity.
Z=s.zeros(2); E=s.eye(2)
def block(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
gam=[block(Z,I*p,-I*p,Z) for p in (p1,p2,p3)] + [block(Z,E,E,Z)]
for a in range(4):
    for b in range(4): assert gam[a]*gam[b]+gam[b]*gam[a]==2*int(a==b)*s.eye(4)
# Unit charge metric in #949.
j=s.Matrix([[0,1],[-1,0]])
C=block(-j,Z,Z,j); R=C*gam[3]
planes=list(combinations(range(4),2))
for a in range(4):
    G=s.zeros(2)
    for mu in range(4):
        for i,j in planes:
            S=(gam[i]*gam[j]*gam[mu]).row(a)
            T=(int(mu==i)*gam[j]-int(mu==j)*gam[i]).row(a)
            assert S*S.H==s.ones(1)
            B=s.Matrix.vstack(S,T)
            G+=B*B.H
    assert s.simplify(G)==s.Matrix([[24,-12],[-12,12]])
assert s.zeros(4)==sum((gam[mu]*gam[0]*gam[1]*gam[mu] for mu in range(4)),s.zeros(4))
# x=-e4, r=1. derivative-reflected block. Test using actual field convention S_f= -gamma*x*C^-1 / (pi^2*r^4).
x=[0,0,0,-1]; e=[1,1,1,-1]
G={}
for mu in range(4):
    for nu in range(4):
        D=s.zeros(4)
        for a in range(4):
            d=-4*(int(mu==a)*x[nu]+int(nu==a)*x[mu]+int(mu==nu)*x[a])+24*x[a]*x[mu]*x[nu]
            D+=-d*gam[a]*C.inv()
        G[mu,nu]=s.simplify(-e[mu]*R*D)
        if mu==nu: assert G[mu,nu]==(12 if mu==3 else 4)*s.eye(4)
        elif mu<3 and nu<3: assert G[mu,nu]==s.zeros(4)
        else: assert G[mu,nu]*G[mu,nu].H==16*s.eye(4)
for a in range(4):
    total=0
    for i,j in planes:
        S=gam[j].row(a); T=-gam[i].row(a)
        q=(S*G[i,i]*S.H+T*G[j,j]*T.H+S*G[i,j]*T.H+T*G[j,i]*S.H)[0]
        q=s.simplify(q)
        assert q.is_real and q>=8,(a,i,j,q)
        total+=12*q
    assert total>=576
    print("spin",a,"free divergence reflected bound/value:",total)
print("PASS exact 4 Clifford components and six planes")
