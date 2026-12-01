"""Exact finite controls for local signed history augmentation; actual proof in note."""
from fractions import Fraction as F
from itertools import product
import sympy as s
import random
random.seed(143)
# scalar warm/cold estimates and global reserve (energy units B_R E)
checks=0
for _ in range(300):
    a,b,u,E=[F(random.randrange(30),10) for _ in range(4)]
    if u*u <= (a+b+u/4)**2+2*E:
        assert u*u <= 6*a*a+6*b*b+4*E
        checks+=1
    assert (a+b)**2<=2*a*a+2*b*b
    checks+=1
for L,Lp in product([3,5,7],repeat=2):
    R=L*Lp;BR=F(R**3*(R*R-1),8)
    C=max(13,12*L,4*L,8*BR)
    for _ in range(30):
        e,q,c,E=[F(random.randrange(30),10) for _ in range(4)]
        u=6*e+6*L*q+2*L*c+4*BR*E
        v=2*(u+e)/L
        assert u+v<=C*(e+q+c+E)
        assert -u/(2*C)+e+q+c+E>=(u+v)/(2*C)
        checks+=2
# Actual 4D nested centered path length and footprint (each coordinate).
geom=0
for L,Lp in product([3,5,7],repeat=2):
    h=(L-1)//2;hp=(Lp-1)//2;hr=(L*Lp-1)//2
    pts=[L*X+r for X in range(-hp,hp+1) for r in range(-h,h+1)]
    assert sorted(pts)==list(range(-hr,hr+1))
    for X,r in product(range(-hp,hp+1),range(-h,h+1)):
        p=L*X; x=p+r
        assert max(abs(p),abs(x))<=hr
        assert abs(p)+abs(r)<=hr
        geom+=1
# Exact local exterior factor and singular unaugmented Gaussian restoration.
def mul(a,b):
    c={}
    for x,v in a.items():
        for y,w in b.items():
            if x&y:continue
            sg=(-1)**sum((y&((1<<j)-1)).bit_count() for j in range(x.bit_length()) if x>>j&1)
            c[x|y]=c.get(x|y,0)+sg*v*w
    return {x:v for x,v in c.items() if v}
def exp(a,n):
    o={0:F(1)};p=o
    for j in range(1,n//2+1):
        p={x:v/j for x,v in mul(p,a).items()}
        for x,v in p.items():o[x]=o.get(x,0)+v
        o={x:v for x,v in o.items() if v}
    return o
def q(A):return {(1<<i)|(1<<j):F(A[i,j]) for i in range(A.rows) for j in range(i+1,A.rows) if A[i,j]}
# Full site 12 original charge pairs (C = sigma1 ⊗ ε), exact product and inverse.
C4=s.kronecker_product(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,1],[-1,0]]))
C12=s.diag(C4,C4,C4)
Q=q(C12)
E=exp(Q,12)
assert len(Q)==6 and len(E)==64
for H in [F(1,2),F(1),F(3),F(5,2)]:
    assert sum(abs(v)*H**m.bit_count() for m,v in E.items())==(1+H*H)**6
assert mul(E,exp({x:-v for x,v in Q.items()},12))=={0:F(1)}
# Actual block operator form but reduced spin-block fixture: L=4 here
# deliberately square sqrt L for rational arithmetic, not a physical odd stage;
# use L=9 instead to match an odd ratio in the reduced algebra.
C=C4
L=9; Q0=s.eye(4);Q1=s.zeros(4)
D=s.zeros(4)
J=(D+Q0.T*Q0).row_join(-3*Q0.T).col_join((-3*Q0).row_join(L*s.eye(4)+Q1.T*Q1))
P=s.diag(s.zeros(4),s.eye(4))
Jb=J+P
assert J.det()==0 and Jb.det()!=0
Cj=s.diag(C,C)
a=q(Cj*J); ab=q(Cj*Jb);p=q(Cj*P)
original=exp({x:-v for x,v in a.items()},8)
restored=mul(exp({x:-v for x,v in ab.items()},8),exp(p,8))
assert original==restored and 255 not in original
assert 255 in exp({x:-v for x,v in ab.items()},8)
print('PASS scalar energy controls',checks,'actual nested-coordinate geometry',geom,'full-site cold polynomial 64 coefficients, 4 weights and exact inverse, singular augmented restoration 256 coefficients')
