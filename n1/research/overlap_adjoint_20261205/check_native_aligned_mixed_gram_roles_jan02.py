#!/usr/bin/env python3
"""Exact rational complex two-column/aligned mixed Gram role replay."""
import itertools
import random
import sympy as s
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ_I
def dm(M): return DomainMatrix.from_Matrix(M.applyfunc(s.expand), fmt='dense').convert_to(QQ_I)
def det(M): return QQ_I.to_sympy(dm(M).det())
def inv(M): return dm(M).inv().to_Matrix()
F=s.Rational
I=s.I
rng=random.Random(20270102)
eye4=s.eye(4);eye2=s.eye(2)
rot=lambda a,b:s.Matrix([[a,-b],[b,a]])
R0=s.diag(rot(F(3,5),F(4,5)),rot(F(5,13),F(12,13)))
R=s.diag(R0,R0)
D=s.diag(R0,eye2)
assert R.det()==D.det()==1
Pbas=s.Matrix.vstack(F(3,5)*eye4,F(4,5)*eye4)
Qbas=s.Matrix.vstack(-F(4,5)*eye4,F(3,5)*eye4)
P=Pbas*Pbas.T
Hbas=s.Matrix.vstack(F(5,13)*eye2,F(12,13)*eye2)
Nbas=s.Matrix.vstack(-F(12,13)*eye2,F(5,13)*eye2)
H=Hbas*Hbas.T
def af(S):
    return s.Matrix.vstack(s.Matrix.hstack(eye4,s.zeros(4)),S[2:4,:])
def ag(T):
    return s.Matrix.vstack(T[:4,:],s.Matrix.hstack(s.zeros(2),eye2))
n=0;exterior=0
for alpha in [F(1), F(7,5), F(3,5)+F(2,7)*I]:
    for ci in range(4):
        C=s.diag(*[q*eye2 for q in [F(ci+1,9),F(2-ci,8)]])
        B=s.eye(8)+Qbas*C*Pbas.T
        S0=s.Matrix.hstack(eye2,F(ci+1,7)*eye2)
        S=alpha*s.diag(S0,S0)
        T=alpha*s.diag(S0.T,S0.T)  # analytic paired partner, NOT S.H
        Sp=S*R;Tp=R.T*T
        AF,AG=af(S),ag(T); AF0,AG0=af(Sp),ag(Tp)
        assert (T.T-S).applyfunc(s.expand)==s.zeros(4,8)
        assert (AF*R-D*AF0).applyfunc(s.expand)==s.zeros(6,8) and (AG-D*AG0).applyfunc(s.expand)==s.zeros(6,4)
        Bnew=R*B*R.T
        A=s.Matrix.hstack(AF*Bnew*R*Pbas,AG*Nbas)
        A0=s.Matrix.hstack(AF0*B*Pbas,AG0*Nbas)
        assert A.applyfunc(s.expand)==(D*A0).applyfunc(s.expand)
        if det(A)==0:
            continue
        assert s.expand(det(A)-det(A0))==0
        # exact inverse rows lifted back to physical fine/coarse spaces
        ia=inv(A);ib=inv(A0)
        K=R*Pbas*ia[:4,:];L=Nbas*ia[4:,:]
        K0=Pbas*ib[:4,:];L0=Nbas*ib[4:,:]
        simp=lambda M:M.applyfunc(s.expand)
        assert simp(K-R*K0*D.T)==s.zeros(8,6)
        assert simp(L-L0*D.T)==s.zeros(4,6)
        Y=-L*AG*H;Y0=-L0*AG0*H
        M=Bnew*K*AF; M0=B*K0*AF0
        Eh=Bnew*K*AG*H; Eh0=B*K0*AG0*H
        Ep=L*AF; Ep0=L0*AF0
        assert simp(Y-Y0)==s.zeros(4)
        assert simp(M-R*M0*R.T)==s.zeros(8)
        assert simp(Eh-R*Eh0)==s.zeros(8,4)
        assert simp(Ep-Ep0*R.T)==s.zeros(4,8)
        Q=s.Matrix(8,8,lambda i,j:F(rng.randrange(-2,3),5))
        Q0=R.T*Q*R
        assert s.expand(s.trace(M*Q)-s.trace(M0*Q0))==0
        assert simp(Ep*Q*Eh-Ep0*Q0*Eh0)==s.zeros(4)
        for _ in range(8):
            k=rng.randrange(2,7) # complementary degree in coarse target
            u=rng.sample(range(8),k); v=rng.sample(range(4),6-k)
            l=s.Matrix.hstack((AF*R)[:,u],AG[:,v])
            r=s.Matrix.hstack(AF0[:,u],AG0[:,v])
            assert s.expand(det(l)-det(r))==0
            exterior+=1
        n+=1
assert n==12
print(f"PASS: {n} exact full mixed Gram/inverse/role/variation cases (including analytic complex paired columns), {exterior} augmented exterior coefficient identities")
