"""Exact supporting checks, not a full chart/conditional gauge solver."""
from fractions import Fraction as F
from itertools import product
import random
import sympy as s
random.seed(143)
# Local tag-DAG resummation with held sites and held bonds. Free bonds touching
# free sites must be summed; some site/bond weights exactly zero.
tagchecks=0
edges=[(0,1),(1,2),(2,3),(0,3)]
for _ in range(120):
    free_sites={i for i in range(4) if random.randrange(2)}
    free_bonds={j for j,(a,b) in enumerate(edges) if a in free_sites or b in free_sites}
    free_bonds |= {j for j in range(4) if random.randrange(2)}
    held_sites={i:random.randrange(2) for i in range(4) if i not in free_sites}
    sm={i:F(random.randrange(5),4) for i in free_sites}
    pm={(j,a,b):F(random.randrange(5),4) for j in free_bonds for a,b in product(range(2),repeat=2)}
    z=F(0)
    for av in product(range(2),repeat=len(free_sites)):
        rv=dict(held_sites);rv.update(zip(sorted(free_sites),av))
        A=F(1)
        for i in free_sites:A*=sm[i] if rv[i] else 1-sm[i]
        for bv in product(range(2),repeat=len(free_bonds)):
            P=A
            for j,v in zip(sorted(free_bonds),bv):
                i,l=edges[j];p=pm[j,rv[i],rv[l]]
                P*=p if v else 1-p
            z+=P
    assert z==1
    tagchecks+=1

# Exact nested replica geometry. Symbolic directed terminal bond words and
# cancellation (no commute) verify lifted plaquettes and straight transports.
def reduceword(w):
    out=[]
    for e,d in w:
        if out and out[-1]==(e,-d):out.pop()
        else:out.append((e,d))
    return out
def neg(w):return [(e,-d) for e,d in reversed(w)]
def parent(x,L):return tuple((v+(L-1)//2)//L for v in x)
def plus(x,mu):return tuple(v+(j==mu) for j,v in enumerate(x))
def lift(x,mu,L):
    y=plus(x,mu);a=parent(x,L);b=parent(y,L)
    return [] if a==b else [((a,mu),1)]
def pword(x,mu,nu,L):
    return reduceword(lift(x,mu,L)+lift(plus(x,mu),nu,L)+neg(lift(plus(x,nu),mu,L))+neg(lift(x,nu,L)))
geom=0
for L,Lp in product([3,5,7],repeat=2):
    R=L*Lp
    for _ in range(100):
        x=tuple(random.randrange(-2*R,2*R) for _ in range(4))
        assert parent(parent(x,L),Lp)==parent(x,R)
        mu,nu=random.sample(range(4),2)
        w=pword(x,mu,nu,R)
        a=parent(x,R)
        crossed=(parent(plus(x,mu),R)!=a and parent(plus(x,nu),R)!=a)
        target=[((a,mu),1),((plus(a,mu),nu),1),((plus(a,nu),mu),-1),((a,nu),-1)] if crossed else []
        assert w==target
        # actual straight R-path between the actual embedded terminal roots
        z=tuple(R*v for v in a);path=[]
        for j in range(R):
            path+=lift(z,mu,R);z=plus(z,mu)
        assert path==[((a,mu),1)]
        geom+=1
# Witness/late energy arithmetic with exact fractions.
energy=0
for _ in range(300):
    k=random.randrange(1,50);D=random.randrange(1,20);a=F(random.randrange(1,20),100)
    n=(k+D-1)//D
    assert a*k/D<=a*n
    C=F(random.randrange(1,100),10);b=4*C/a+1
    assert -b*a*k/2+C*k<=-b*a*k/4
    energy+=2
# Finite rank supported determinant illustration, including jump in a local
# auxiliary pin. Exact scalar spin-trivial real positive blocks.
C=s.kronecker_product(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,1],[-1,0]]))
def pf(A):
    if not A.rows:return s.Integer(1)
    return sum((-1)**(j+1)*A[0,j]*pf(A.extract([i for i in range(1,A.rows) if i!=j],[i for i in range(1,A.rows) if i!=j])) for j in range(1,A.rows))
pfchecks=0
for _ in range(24):
    x=s.Rational(random.randrange(1,10),3);y=s.Rational(random.randrange(1,10),3)
    d=s.Rational(random.randrange(1,10),3)
    M=s.diag(x*s.eye(4),d*s.eye(4));Mp=s.diag(y*s.eye(4),d*s.eye(4))
    Cj=s.diag(C,C)
    assert (Mp-M).rank()<=4
    assert pf(Cj*M)/pf(Cj)==x*x*d*d
    assert pf(Cj*Mp)/pf(Cj)==y*y*d*d
    assert (pf(Cj*Mp)/pf(Cj*M))**2==Mp.det()/M.det()
    pfchecks+=1
print('PASS exact local tag DAG',tagchecks,'nested literal geometry',geom,'witness/late energy',energy,'local positive Pf ratio',pfchecks)
