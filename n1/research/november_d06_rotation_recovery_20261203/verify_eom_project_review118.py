#!/usr/bin/env python3
"""Independent exact rational complex projected-Wilson EOM checks, with true AP seam.
Finite checks, not a hard thermal bound.
"""
import sympy as S
from itertools import product
from functools import lru_cache
R=S.Rational; I=S.I
Z=S.zeros(2); eps=S.Matrix([[0,1],[-1,0]])
g0=S.diag(1,1,-1,-1); gp=(S.eye(4)+g0)/2;gm=(S.eye(4)-g0)/2
sig=(S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1))
gs=tuple(Z.row_join(I*s).col_join((-I*s).row_join(Z)) for s in sig)
g5=g0*gs[0]*gs[1]*gs[2]
Cspin=Z.row_join(eps).col_join(eps.row_join(Z))
xx=S.kronecker_product
# Three distinct spatial sites, actual SO(3) adjoint signed-permutation links.
# Use one spatial axis with 3 choices of spin gamma, not a replacement for 3-D proof.
rots=(S.eye(3),S.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),S.Matrix([[0,0,1],[1,0,0],[0,1,0]]))
assert rots[1]*rots[2]!=rots[2]*rots[1]
def diag(*m):return S.diag(*m)
def Tsp(t):
    m=S.zeros(9)
    for k in range(3):
        j=(k+1)%3;m[3*k:3*k+3,3*j:3*j+3]=(-1 if k==2 else 1)*rots[(t+k)%3]
    return m

def is0(a):return not any(a)
def nz(a):return any(a)
def eq(a,b):return is0(a-b)
P=xx(gp,S.eye(9));Q=xx(gm,S.eye(9));C=xx(Cspin,S.eye(9));Cinv=C.inv();G=xx(g5,S.eye(9));Id=S.eye(36)
sharp=lambda x:Cinv*x.T*C
theta=lambda x:G*x.conjugate().T*G
bdiag=xx(S.eye(2),S.eye(9))
def fixture(s,t):
    ts=Tsp(t); f=diag(S.eye(3),S.zeros(3),S.zeros(3)); h=gs[s]
    # Keep 3 inactive spatial diagonal contributions in the mass const; one axis is actual AP transport.
    L=R(33+t,10)*Id-xx((S.eye(4)-h)/2,ts)-xx((S.eye(4)+h)/2,ts.T)
    B=-xx((S.eye(4)-h)/2,f*ts)+xx((S.eye(4)+h)/2,ts.T*f)
    E=diag((L[:18,:18]).inv(),S.zeros(18))
    assert eq(sharp(L),L) and eq(theta(L),L)
    assert eq(sharp(B),-B) and eq(theta(B),-B)
    assert eq(P*L*E,P) and eq(E*L*P,P)
    return L,B,E
n=0;ncov=0;nonzero=0
for s in range(3):
    F=[fixture(s,t) for t in range(4)]
    for t in range(4):
        j=(t+1)%4; Li,Bi,Ei=F[t]; Lj,Bj,Ej=F[j]
        U=(-1 if t==3 else 1)*xx(S.eye(4),diag(*(rots[(k+2*t)%3] for k in range(3))))
        assert eq(sharp(U),U.T)
        for side in range(2):
            J=(Bi*P*U if side==0 else P*U*Bj)/4
            Ri=Li*Ei; Sj=Ej*Lj
            a=Ei*J; bs=(Id-Ri)*J*Ej; b=sharp(bs)
            W=(Id-Ri)*J*(Id-Sj)
            assert eq(J,Li*a+bs*Lj+W)
            assert eq(P*a,a) and eq(Q*b,b) and eq(Q*W*Q,W)
            assert is0(Q*a) and is0(P*b)
            assert eq(theta(a),sharp(a)) and eq(theta(b),sharp(b)) and eq(theta(W),sharp(W))
            # Full global block H * A + A^sharp * H: determine actual nonzero blocks without assuming time-locality.
            H={};A={(t,j):a,(j,t):b};AS={(i,k):sharp(v) for (k,i),v in A.items()}
            for k in range(4):
                w=(k+1)%4; uk=(-1 if k==3 else 1)*xx(S.eye(4),diag(*(rots[(h+2*k)%3] for h in range(3))))
                H[k,w]=Q*uk;H[w,k]=P*uk.T
            def blockprod(A,B):
                c={}
                for (u,v),X in A.items():
                    for (w,z),Y in B.items():
                        if v==w:
                            zz=X*Y
                            if nz(zz):c[u,z]=c.get((u,z),S.zeros(36))+zz
                return c
            hA=blockprod(H,A); AsH=blockprod(AS,H)
            assert set(hA).issubset({(t,t),(j,j)}) and set(AsH).issubset({(t,t),(j,j)})
            assert eq(hA.get((t,t),S.zeros(36)),Q*U*b) and eq(hA.get((j,j),S.zeros(36)),P*U.T*a)
            for k in (t,j):
                X=hA.get((k,k),S.zeros(36))+AsH.get((k,k),S.zeros(36))
                assert eq(sharp(X),X) and eq(theta(X),X)
            # Gauge covariance on both endpoint slices independently, with native connector transformation.
            Gt=xx(S.eye(4),diag(rots[2],rots[1],rots[0])); Gj=xx(S.eye(4),diag(rots[1],rots[0],rots[2]))
            Lit=Gt*Li*Gt.T; Eit=Gt*Ei*Gt.T;Ljt=Gj*Lj*Gj.T;Ejt=Gj*Ej*Gj.T; Jt=Gt*J*Gj.T
            Wt=(Id-Lit*Eit)*Jt*(Id-Ejt*Ljt)
            assert eq(Wt,Gt*W*Gj.T) and eq(Eit*Jt,Gt*a*Gj.T)
            # Nonzero controls for the actual residual and two-gauge diagonal reattachments.
            nonzero+=int(nz(W));n+=1;ncov+=1
assert nonzero
print(f'PASS {n} exact complex AP upper-block/L-EOM/no-second-hop and gamma5 compatibility; {ncov} independent two-slice gauge covariance; {nonzero} nonzero inner residual controls')
# Additional sign audit by direct exterior-coefficient multiplication, no inverse or Wick trace.
# A acts on ordered Grassmann variables; exponent is -Q(D).
def exmul(P,Q):
    out={}
    for a,u in P.items():
        for b,v in Q.items():
            if a&b:continue
            inversions=sum((b&((1<<i)-1)).bit_count() for i in range(8) if (a>>i)&1)
            c=a|b;out[c]=out.get(c,0)+(-1)**inversions*u*v
    return {k:v for k,v in out.items() if v}
def quad(M):return {(1<<i)|(1<<j):M[i,j] for i in range(8) for j in range(i+1,8) if M[i,j]}
def efexp(M):
    out={0:S.Integer(1)}; h=out.copy();f=quad(-M)
    for i in range(1,5):
        h={k:v/i for k,v in exmul(h,f).items()}
        for k,v in h.items():out[k]=out.get(k,0)+v
    return out
ncontact=0
for q in range(1,8):
    D=S.zeros(8);J=S.zeros(8);A=S.zeros(8)
    for k in range(0,8,2):D[k,k+1]=R(q+k+1,3)
    D[0,5]=R(3,7);D[2,7]=R(2,5)
    D=D-D.T
    A[0,4]=R(q,5);A[3,7]=R(2,3);A[6,2]=R(1,7)
    J[1,4]=R(1,2);J[2,7]=q;J[0,5]=R(2,3);J=J-J.T
    E=A.T*D+D*A;dJ=A.T*J+J*A
    exponent=efexp(D); full=255
    l=exmul(exmul(quad(E),quad(J)),exponent).get(full,0)
    rr=exmul(quad(dJ),exponent).get(full,0)-S.trace(A)*exmul(quad(J),exponent).get(full,0)
    assert l==rr
    ncontact+=int(rr!=0)
assert ncontact
print(f'PASS 7 direct exterior/Berezin contact-sign checks ({ncontact} nonzero contacts), undivided no Wick inverse')
