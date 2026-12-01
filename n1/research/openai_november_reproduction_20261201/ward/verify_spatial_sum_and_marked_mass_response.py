"""Exact CAR and occupied/exterior mark replay; no gauge integral."""
import sympy as S

def ann(n,j):
    out=S.zeros(2**n)
    for i in range(2**n):
        if (i>>j)&1: out[i^(1<<j),i]=(-1)**sum((i>>k)&1 for k in range(j))
    return out

# Two independent gauge bonds with their noncommuting SU(2) generators,
# kept alongside three canonical CAR sites in the exact anticommutator.
sigma=[S.Matrix(x)/2 for x in ([[0,1],[1,0]],[[0,-S.I],[S.I,0]],[[1,0],[0,-1]])]
JJ=[[S.kronecker_product(s,S.eye(2)) for s in sigma],
    [S.kronecker_product(S.eye(2),s) for s in sigma]]
A=[JJ[0][0]+2*JJ[0][1],JJ[0][2]+S.I*JJ[1][1],JJ[1][2]+JJ[1][0]]
C=[ann(3,i) for i in range(3)]
BB=sum((S.kronecker_product(a,c) for a,c in zip(A,C)),S.zeros(32))
actual=BB.H*BB+BB*BB.H
contract=sum((S.kronecker_product(a*a.H,S.eye(8)) for a in A),S.zeros(32))
ordered=sum((S.kronecker_product(A[i].H*A[j]-A[j]*A[i].H,C[i].H*C[j])
             for i in range(3) for j in range(3)),S.zeros(32))
assert ordered!=S.zeros(32) and actual==contract+ordered
print('Two-link spatial CAR sum: exact 32×32 anticommutator, nonzero ordered same-edge contact retained.')

# A two-mode full (not occupancy-projected) triangular Fock multiplier.
# The gauge parameter rotates b and changes the pairing and scalar Wilson factor.
m,u=S.symbols('m u',real=True)
a,b=1+m,4+m
U=S.Matrix([[S.cos(u),-S.sin(u)],[S.sin(u),S.cos(u)]])
A0,A1=ann(2,0),ann(2,1)
R=(S.Rational(1,7)+u/3)*A0*A1
Mb=S.diag(S.sqrt(a*b),1,1,1)
Mb[1:3,1:3]=U*S.diag(S.sqrt(b),S.sqrt(a))*U.T
L=S.sqrt(1+5*u)*(S.eye(4)+R)*Mb
ev=lambda expr:S.simplify(expr.subs({u:0,m:0}))
L0,Lm,Lu,Lmu=[ev(expr) for expr in (L,L.diff(m),L.diff(u),L.diff(m,u))]
inv=L0.inv()
h=S.diag(1/a+1/b,1,1,0)
h[1:3,1:3]=U*S.diag(1/b,1/a)*U.T
H,Du=ev(h),ev(h.diff(u))
assert Lm==L0*H/2
ap=L0*L0.T
ap_m=Lm*L0.T+L0*Lm.T
ap_u=Lu*L0.T+L0*Lu.T
ap_mu=Lmu*L0.T+Lu*Lm.T+Lm*Lu.T+L0*Lmu.T
omega=inv*Lu
J=inv*ap_u*inv.T
dJ=inv*ap_mu*inv.T-(H*J+J*H)/2
assert J==omega+omega.T
assert dJ==Du+((omega-omega.T)*H-H*(omega-omega.T))/2
for HL,HR in [(A0,S.eye(4)),(S.eye(4),A1.T),(A0,A1.T),(A0*A1,A1.T*A0.T)]:
    Lp,Rp=inv*HL*L0,L0.T*HR*inv.T
    X=Lp*Rp
    actual=inv*HL*ap_m*HR*inv.T-(H*X+X*H)/2
    assert actual==((Lp*H-H*Lp)*Rp+Lp*(H*Rp-Rp*H))/2
print('Exact mixed mass-force derivative, including all occupancy sectors and scalar spatial factor; 4 actual pin order tests.')
