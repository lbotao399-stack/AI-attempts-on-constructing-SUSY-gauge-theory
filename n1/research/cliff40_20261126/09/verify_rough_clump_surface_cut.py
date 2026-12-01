"""Exact finite spin-pair compression controls; NOT a physical lattice simulation."""
from fractions import Fraction as F
from itertools import product
import sympy as s

def pf(A):
    n=A.rows
    if n==0:return s.Integer(1)
    if n%2:return s.Integer(0)
    return sum((-1)**(j+1)*A[0,j]*pf(A.extract([i for i in range(1,n) if i!=j],[i for i in range(1,n) if i!=j])) for j in range(1,n))
def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,0)+v
    return {k:v for k,v in c.items() if v}
def mul(a,b):
    c={}
    for I,v in a.items():
        for J,w in b.items():
            if I&J:continue
            sign=(-1)**sum((J & ((1<<i)-1)).bit_count() for i in range(I.bit_length()) if I>>i&1)
            c[I|J]=c.get(I|J,0)+sign*v*w
    return {k:v for k,v in c.items() if v}
def exp(a,n):
    out={0:s.Integer(1)}; term=out
    for k in range(1,n//2+1):
        term={j:v/k for j,v in mul(term,a).items()}
        out=add(out,term)
    return out
def quad(K):
    return {(1<<i)|(1<<j):K[i,j]-K[j,i] for i in range(K.rows) for j in range(i+1,K.rows) if K[i,j]!=K[j,i]}
def norm(a):return sum(abs(v) for v in a.values())
def rows(A):return max(sum(abs(A[i,j]) for j in range(A.cols)) for i in range(A.rows))
cases=0
J=s.Matrix([[0,1],[-1,0]])
C=s.diag(J,J,J)
for x,y,z in product(range(-1,2),repeat=3):
    M=s.kronecker_product(s.Matrix([[4,x,z],[x,5,y],[z,y,6]]),s.eye(2))
    M0=s.kronecker_product(s.Matrix([[4,x,0],[x,5,0],[0,0,6]]),s.eye(2))
    D=M-M0
    G,G0=M.inv(),M0.inv()
    assert C*M==-(C*M).T and C*M0==-(C*M0).T
    assert pf(C*M)>0 and pf(C*M0)>0
    assert pf(C*M)**2==M.det()
    assert G-G0==-G0*D*G
    assert norm(quad((G-G0)*C.inv()))<=rows(G0)*rows(G)*sum(abs(t) for t in D)
    E,E0=quad(G*C.inv()),quad(G0*C.inv())
    dE=add(E,{k:-v for k,v in E0.items()})
    assert exp(E,6)==mul(exp(dE,6),exp(E0,6))
    E_C={k:v for k,v in E0.items() if k<16}
    E_D={k:v for k,v in E0.items() if k&15==0}
    assert exp(E0,6)==mul(exp(E_C,6),exp(E_D,6))
    cases+=1
ratios=0
for r1,r2,z in product(range(1,6),repeat=3):
    vals=(F(r1),F(r2),F(z)); a,b=min(vals),max(vals); avg=sum(vals)/3
    assert all(a/b<=r/avg<=b/a for r in vals)
    ratios+=1
print(f"PASS {cases} exact charge/Pf/resolvent/exterior-cut cases + {ratios} normalized-ratio controls")
