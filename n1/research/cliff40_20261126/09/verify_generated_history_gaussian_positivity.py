"""Exact finite algebra and SU(2) checks; not a numerical full lattice audit."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as s

def add(a,b):
    c=a.copy()
    for m,v in b.items():
        c[m]=c.get(m,0)+v
        if not c[m]: c.pop(m)
    return c
def scale(a,t):
    return {m:v*t for m,v in a.items() if v*t}
def mul(a,b):
    c={}
    for x,v in a.items():
        for y,w in b.items():
            if x&y: continue
            sign=(-1)**sum((y&((1<<j)-1)).bit_count() for j in range(x.bit_length()) if x>>j&1)
            c[x|y]=c.get(x|y,0)+sign*v*w
    return {m:v for m,v in c.items() if v}
def exp(a,n):
    p={0:s.Integer(1)}; out=p
    for k in range(1,n//2+1):
        p=scale(mul(p,a),s.Rational(1,k));out=add(out,p)
    return out
def log(a,n):
    z=add(a,{0:-1});p={0:s.Integer(1)};out={}
    for k in range(1,n//2+1):
        p=mul(p,z);out=add(out,scale(p,s.Rational((-1)**(k+1),k)))
    return out
def quadratic(A):
    assert A.T==-A
    return {(1<<i)|(1<<j):A[i,j] for i in range(A.rows) for j in range(i+1,A.rows) if A[i,j]}
def pf(A):
    n=A.rows
    if not n:return s.Integer(1)
    return sum((-1)**(j+1)*A[0,j]*pf(A.extract([i for i in range(1,n) if i!=j],[i for i in range(1,n) if i!=j])) for j in range(1,n))
C=s.kronecker_product(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,1],[-1,0]]))
def schur(D,Q,L):
    M=D+Q.T*Q
    Cf=s.diag(*[C]*(D.rows//4)); Cc=s.diag(*[C]*(Q.rows//4))
    b=pf(Cf*M)/pf(Cf)*s.Integer(L)**(-Q.rows//2)
    return b,L*(s.eye(Q.rows)-Q*M.inv()*Q.T)
def direct(D,Q,L,R=None):
    # Variables retain chi first, then fine lambda; oriented integration /Pf(Cf).
    N,n=Q.rows,Q.cols; Cf=s.diag(*[C]*(n//4));Cc=s.diag(*[C]*(N//4))
    M=D+Q.T*Q
    cross=-s.sqrt(L)*Cc*Q
    A=(L*Cc).row_join(cross).col_join((-cross.T).row_join(Cf*M))
    E=exp(scale(quadratic(A),-1),N+n)
    out={}
    top=((1<<n)-1)<<N
    for k,v in E.items():
        if k&top==top:out[k^top]=v/pf(Cf)*s.Integer(L)**(-N//2)
    return out

# Exact rescaled Schur plus complete Berezin verification. Rational positive matrices
# with two fine spin blocks and one coarse spin block. Reduced geometry, actual C.
num=0; mixtures=[]
for L,d,e,q,r in [(9,1,3,F(3,5),F(4,5)),(25,2,5,F(1,3),F(2,3)),(9,F(1,2),4,F(-2,3),F(1,3))]:
    d,e,q,r=map(s.Rational,(d,e,q,r));D=s.diag(d*s.eye(4),e*s.eye(4))
    Q=(q*s.eye(4)).row_join(r*s.eye(4));assert q*q+r*r<=1
    b,Dnew=schur(D,Q,L)
    assert b>0 and all(x>0 for x in Dnew.eigenvals())
    exact=direct(D,Q,L)
    assert exact==scale(exp(scale(quadratic(C*Dnew),-1),4),b)
    mixtures.append((b,Dnew))
    num+=1
# Actual generated mixture, canonical degree-two extraction, nonzero quartic,
# second pre-gauge fermion body and expectation ratio for full canonical W.
weights=[s.Rational(1,2),s.Rational(1,3),s.Rational(1,6)]
P={};Dbar=s.zeros(4)
for w,(_,D) in zip(weights,mixtures):
    P=add(P,scale(exp(scale(quadratic(C*D),-1),4),w));Dbar+=w*D
Phi=scale(log(P,4),-1)
W=add(Phi,scale(quadratic(C*Dbar),-1))
assert W and all(k.bit_count()==4 for k in W)
for L in [3,5,9,25]:
    Q=s.eye(4)
    f=sum(w*schur(D,Q,L)[0] for w,(_,D) in zip(weights,mixtures))
    M=Dbar+Q.T*Q
    integral=mul(exp(scale(quadratic(C*M),-1),4),exp(scale(W,-1),4))[15]/pf(C*M)
    assert f==schur(Dbar,Q,L)[0]*integral and f>0 and integral>0
# Margin exact arithmetic.
count=0
for L,d in product([3,5,9,27],map(F,['1/100','1/2','1','2','3','9'])):
    nxt=L*d/(1+d)
    assert nxt>0 and nxt>=min(d,F(2))
    for a,b in product(map(F,['-2','-1/2','0','1','3']),repeat=2):
        assert d*(a+b)**2<=(1+d)*(a*a+d*b*b)
        count+=1

# Actual quaternion SU2 commuting/fixed-axis calculation, exact rational pairs.
def cross(v,w):return (v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0])
def qmul(q,r):
    a,v=q[0],q[1:];b,w=r[0],r[1:];vxw=cross(v,w)
    return (a*b-sum(x*y for x,y in zip(v,w)),*(a*y+b*x+z for x,y,z in zip(v,w,vxw)))
def inv(q):return (q[0],*(-x for x in q[1:]))
quats=[(F(3,5),F(4,5),F(0),F(0)),(F(3,5),F(0),F(4,5),F(0)),(F(1,2),F(1,2),F(1,2),F(1,2))]
qc=0
for q,r in product(quats,repeat=2):
    E=s.eye(3)
    def ad(u):
        return s.Matrix.hstack(*[s.Matrix(qmul(qmul(u,(0,*E[:,j])),inv(u))[1:]) for j in range(3)])
    V=(ad(q)-s.eye(3)).col_join(ad(r)-s.eye(3))
    assert V.rank()==(2 if q==r else 3)
    for w in [(F(1),F(2),F(3)),(F(2,3),F(-1,5),F(4,7))]:
        a=qmul(q,(0,*w));b=qmul((0,*w),q)
        assert tuple(a[i+1]-b[i+1] for i in range(3))==tuple(2*x for x in cross(q[1:],w));qc+=1
print('PASS',num,'full Berezin/Schur, 4 generated mixture body ratios,',count,'margin checks,',qc,'quaternion fixed axis checks, 9 rank cases')
