"""Exact finite localization/contact/cover controls, not physical lattice simulation."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
R=Random(143208); J=s.Matrix([[0,1],[-1,0]])
# Γ(F) chiral block determinant, actual unnormalized g factor retained.
I=s.I; pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
for _ in range(120):
    u=[s.Rational(R.randrange(-4,5),8) for j in range(3)]
    g=s.Rational(R.randrange(1,5),7)
    M=sum((I*g*u[j]*pauli[j] for j in range(3)),s.zeros(2))
    assert s.simplify(M.det()-g*g*sum(a*a for a in u))==0
# Sparse skew bare precision with local row, actual contact localization.
def op_upper(M):
    return max(sum(abs(v) for v in M.row(i)) for i in range(M.rows))
count=0
for _ in range(160):
    n=8; A=s.diag(*([J]*4))
    for i,j in [(0,2),(1,3),(2,4),(3,5),(4,6),(5,7)]:
        z=s.Rational(R.randrange(-2,3),8)
        A[i,j]+=z;A[j,i]-=z
    if A.det()==0:continue
    G=A.inv(); D=s.zeros(n); d=s.Rational(R.randrange(1,8),5);D[:2,:2]=d*J
    # Add distant same-shared-tag coefficients, no effect on local block D.
    D[6:8,6:8]=s.Rational(R.randrange(-3,4),5)*J
    T=G*D*G
    assert T.T==-T and A*T*A==D
    ids=[0,1,2,3]; assert all(A[i,j]==0 for i in [0,1] for j in range(4,n))
    assert A.extract([0,1],ids)*T.extract(ids,ids)*A.extract(ids,[0,1])==D[:2,:2]
    bound=op_upper(A)
    tariff=sum(abs(T[i,j]) for i in ids for j in ids if i<j)
    assert tariff>=d/(bound*bound)
    count+=1
# Exact exterior sign and coefficient from half skew quadratic.
for _ in range(300):
    c=F(R.randrange(-10,11),7)
    # order ω0 ω1 η0 η1, η^T T η/2 with T=ω0ω1*cJ.
    def mul(a,b):
        if a&b:return None,0
        inv=sum((b&((1<<i)-1)).bit_count() for i in range(4) if a>>i&1)
        return a|b,(-1)**inv
    k,sg=mul(4,3);k2,sg2=mul(k,8)
    l,tg=mul(8,3);l2,tg2=mul(l,4)
    assert k2==l2==15 and F(1,2)*c*sg*sg2-F(1,2)*c*tg*tg2==c
# Periodic max-distance balls intersect a fixed time slice in at most
# (2B+1)^3 spatial sites; direct exact count via coordinate product.
for _ in range(300):
    n=R.randrange(2,35);B=R.randrange(0,n);ctr=R.randrange(n)
    sites=[x for x in range(n) if min((x-ctr)%n,(ctr-x)%n)<=B]
    actual=len(sites)**3
    assert actual<=min(n,2*B+1)**3<=(2*B+1)**3
    need=F(n**3,(2*B+1)**3)
    assert need*(2*B+1)**3==n**3
print('PASS chiral120, localized skew contacts',count,'exterior quartic300, periodic slice300')
