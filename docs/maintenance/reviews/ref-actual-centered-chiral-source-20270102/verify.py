import sympy as s
from itertools import product
from functools import lru_cache
J=s.Matrix([[0,1],[-1,0]])
C0=s.diag(J,-J);R0=s.diag(J,J);F0=s.diag(1,1,-1,-1)
gamma=s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]])
I=s.eye(4)
B=(s.Rational(3,5)*I).row_join(s.Rational(4,5)*I)
C=s.diag(C0,C0);R=s.diag(R0,R0);F=s.diag(F0,F0)
def pf(A):
 @lru_cache(None)
 def g(ids):
    if not ids:return s.Integer(1)
    return s.expand(sum((-1)**(j+1)*A[ids[0],ids[j]]*g(ids[1:j]+ids[j+1:]) for j in range(1,len(ids))))
 return g(tuple(range(A.rows)))
cases=[]
for q in range(-3,4):
    K=s.kronecker_product(s.Matrix([[0,s.Rational(q,3)],[-s.Rational(q,3),0]]),gamma)
    cases.append((s.eye(8)+K).inv())
cases += [s.diag(s.zeros(4),I),s.diag(0,0,1,1,1,1,1,1),s.diag(1,1,0,0,1,1,1,1)]
checks=0
def chk(D,B,C,Cc,R,Rc,F,Fc):
    assert D.T*C==C*D and R*D.conjugate()==D*R
    assert D.H==F*D*F and D+D.H==2*D.H*D
    assert B*B.T==s.eye(B.rows) and B*F==Fc*B
    A=D+B.T*B; G=A.inv();L=G*B.T
    E=s.eye(B.rows)-B*L;Dc=2*E
    assert Dc+Dc.H==2*Dc.H*Dc and Dc.H==Fc*Dc*Fc
    assert Dc.T*Cc==Cc*Dc and Rc*Dc.conjugate()==Dc*Rc
    assert Dc.nullspace().__len__()==D.nullspace().__len__()
    # net zero-mode chirality via GW trace
    assert s.trace(F*(s.eye(D.rows)-D))==s.trace(Fc*(s.eye(B.rows)-Dc))
    for v in D.nullspace(): assert L*B*v==v and Dc*B*v==s.zeros(B.rows,1)
    for v in Dc.nullspace(): assert B*L*v==v and D*L*v==s.zeros(D.rows,1)
    assert pf(C*D)/pf(C)==pf(C*A)/pf(C)*s.Rational(1,2)**(B.rows//2)*pf(Cc*Dc)/pf(Cc)
    Kh=G*C-C+2*L*Cc*L.T
    assert Kh.T==-Kh
    Le=(L+F*L*Fc)/2
    Lo=(L-F*L*Fc)/2
    N=L-B.T/2
    assert Lo==N*Dc.H
    W=(Dc.H-s.eye(B.rows))*Cc
    Q1=N*W*Le.T
    Q2=N*W*Lo.T
    assert Q2.T==-Q2
    Knew=Kh+2*(Q1-Q1.T+Q2)
    assert Knew.T==-Knew
    assert F*Knew+Knew*F.T==s.zeros(D.rows)
    P=B.T*B; Z=(G+G.H)/2;Y=(G-G.H)/2; N0=s.eye(D.rows)/2-Z
    assert Z==s.eye(D.rows)-Z*P-P*Z+2*Z*P*Z-2*Y*P*Y
    assert Y*P-P*Y+2*Z*P*Y-2*Y*P*Z==s.zeros(D.rows)
    assert Q1*C.inv()==N0*P*Z
    assert -Q1.T*C.inv()==Z*P*N0
    assert Q2*C.inv()==N0*P*Y
    if D.det()!=0:
      raw=(D.inv()-s.eye(D.rows))*C
      coarse=(Dc.inv()-s.eye(B.rows))*Cc
      assert B*raw*B.T==2*coarse
      assert raw==Kh+2*L*coarse*L.T
      assert raw==Knew+2*Le*coarse*Le.T
for D in cases:
    chk(D,B,C,C0,R,R0,F,F0);checks+=1
# Index +4 singular toy: two independent copies of upper-chiral case.
# Four fine sites, two coarse; this is a finite symmetry diagnostic.
D0=s.diag(0,0,1,1,1,1,1,1)
D=s.diag(D0,D0); BB=s.diag(B,B)
chk(D,BB,s.diag(C,C),s.diag(C0,C0),s.diag(R,R),s.diag(R0,R0),s.diag(F,F),s.diag(F0,F0));checks+=1
print(f"PASS {checks} exact rational all-rank GW, odd-contact and antichiral covariance checks")
