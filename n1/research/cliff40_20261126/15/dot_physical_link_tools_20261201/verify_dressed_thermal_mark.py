"""Exact algebra replay; not an integral or signed endpoint computation."""
import sympy as s
from itertools import product
I = s.I
sig = [s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
q,w1,w2,w3=s.symbols('q w1 w2 w3',real=True)
w=(w1,w2,w3)
W=q*s.eye(2)+sum((I*w[k]*sig[k] for k in range(3)),s.zeros(2))
for a in range(3):
    ta=I*sig[a]/2
    assert (s.trace(ta*W)/2).simplify()==-w[a]/2
    assert (s.trace(-ta*W)/2).simplify()==w[a]/2
    assert (s.trace(W*ta)/2).simplify()==-w[a]/2
    assert (s.trace(-W*ta)/2).simplify()==w[a]/2

def c(d,n):
    z=s.zeros(2**n)
    for y in range(2**n):
        if (y>>d)&1:
            z[y^(1<<d),y]=(-1)**((y&((1<<d)-1)).bit_count())
    return z
comm=lambda a,b:a*b-b*a
n=3
C=[c(i,n) for i in range(n)]
R=2*C[0]*C[1]+3*C[0]*C[2]+5*C[1]*C[2]
Ep=s.eye(8)+R
Em=s.eye(8)-R
assert R*R==s.zeros(8)
B=s.diag(1,2,3)
M=s.diag(*(s.prod(B[d,d] for d in range(n) if not ((f>>d)&1)) for f in range(2**n)))
for h in C+[d.T for d in C]:
    comm1=comm(R,h)
    assert comm(R,comm1)==s.zeros(8)
    assert Em*h*Ep==h-comm1
    assert M.det()!=0
# D and H commute, X generically does not commute with either.
D=s.kronecker_product(s.Matrix([[0,-1],[1,0]]),s.eye(2))
H=s.kronecker_product(s.eye(2),s.Matrix([[0,1],[0,0]]))
assert comm(D,H)==s.zeros(4)
for i in range(1,10):
    V=s.Matrix(4,4,lambda x,y:((x+1)*(y+1)+i*x+i)**3%17)
    X=V.T*V+s.eye(4)
    B=D*H
    assert D*X*H==X*B+comm(D,X)*H
    assert H*X*D==B*X-H*comm(D,X)
print('12 exact oriented SU(2) endpoint derivative identities; 12 triangular CAR conjugation identities; 18 complete opposite-slot transfer reorderings passed')
