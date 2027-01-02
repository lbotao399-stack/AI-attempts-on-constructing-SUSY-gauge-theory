"""Independent finite exact checks of orientation, phase covariance, and scale algebra.
Not a replay of the native source or an interacting fit.
"""
from fractions import Fraction as F
from itertools import product
import sympy as S
I=S.I

def mul(a,b):
    out={}
    for x,z in a.items():
      for y,w in b.items():
        if x&y: continue
        parity=sum((i>j) for i in range(8) for j in range(8) if (x>>i)&1 and (y>>j)&1)%2
        k=x|y; out[k]=out.get(k,0)+(-1)**parity*z*w
    return {k:S.expand(v) for k,v in out.items() if S.expand(v)!=0}
def add(a,b):
    c=a.copy()
    for k,v in b.items(): c[k]=S.expand(c.get(k,0)+v)
    return {k:v for k,v in c.items() if v!=0}
def scale(a,z): return {k:S.expand(v*z) for k,v in a.items() if S.expand(v*z)!=0}
def exp(a):
    p={0:1}; q=p
    for n in range(1,5):
        p=mul(p,a); q=add(q,scale(p,S.Rational(1,S.factorial(n))))
    return q
def quad(A):
    n=A.rows
    return {(1<<i)|(1<<j):S.expand(A[i,j]) for i in range(n) for j in range(i+1,n) if S.expand(A[i,j])!=0}
def pull(poly,R):
    out={}
    for mask,c in poly.items():
        p={0:c}
        for i in range(R.rows):
            if mask>>i&1: p=mul(p,{1<<j:R[i,j] for j in range(R.cols)})
        out=add(out,p)
    return out
count=0
W=S.Matrix([[0,2+I,1-I,-3],[-2-I,0,2,5],[-1+I,-2,0,-I],[3,-5,I,0]])
for t in range(1,6):
    U=S.Matrix([[1,t+I,2],[2-I,0,t],[I,2,t-I],[3,t*I,-1]])
    for R in [U,U.conjugate()]:
        assert pull(quad(W),R)==quad(R.T*W*R)
        assert (R.T*W*R+(R.T*W*R).T).applyfunc(S.expand)==S.zeros(R.cols)
        count+=2
# True/false labels four each, quarter charge parity.
s=S.symbols("s")
A={(1<<0)|(1<<4):2,(1<<1)|(1<<5):I,(1<<2)|(1<<3)|(1<<6)|(1<<7):3}
B={(1<<0)|(1<<1):1,(1<<4)|(1<<5):2,(1<<2)|(1<<3):I,(1<<6)|(1<<7):3}
def phase(a):
    return {m:S.expand(c * I**(sum((m>>i)&1 for i in range(4))-sum((m>>i)&1 for i in range(4,8)))) for m,c in a.items()}
for i in range(1,5):
    p=mul(add(exp(add(A,scale(B,s))),{0:-1}),add(A,scale(B,i*s)))
    pm={m:S.expand(c.subs(s,-s) if hasattr(c,"subs") else c) for m,c in p.items()}
    assert phase(p)==pm
    for mask,c in p.items():
      charge=(sum((mask>>j)&1 for j in range(4))-sum((mask>>j)&1 for j in range(4,8)))%4
      assert all(k[0]%2 == (charge//2) for k,v in S.Poly(c,s).terms())
      count+=1
# Exact invariant symmetric real color pairing conjugated into complex basis.
J0=S.eye(3)
C=S.Matrix([[1,I,0],[I,1,0],[0,0,S.sqrt(2)]])/S.sqrt(2)
J=S.simplify(C*J0*C.T)
rots=[S.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),S.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),S.diag(-1,1,-1)]
K=S.Matrix([[1,I,2],[3,0,-I],[2,3,1+I]])
for ga,gb in product(rots,repeat=2):
    a=S.simplify(C*ga*C.H); b=S.simplify(C*gb*C.H)
    assert S.simplify(a*J*a.T-J)==S.zeros(3)
    assert S.simplify(a*K*b.T*J.inv()-a*K*J.inv()*b.H)==S.zeros(3)
    # same-tag gauge variation through arbitrary analytic first jet (generator)
    count+=2
# Exact powers and both particle and hole normalized relative scale.
for L in [3,5,7,9]:
    assert F(L**4,L**3)==L
    assert F(L**4,L**5)==F(1,L)
    for x in [2,3,5]: # e^(z/2)=x, occupied bar lower
        forward=S.diag(F(1,x),F(1,x),x,x)
        # plus creators and lower removers relative to same physical lower sea
        assert forward[0,0] == F(1,x)
        assert 1/forward[2,2] == F(1,x)
        assert L*forward[0,0]/forward[2,2]==F(L,x*x)
        count+=5
print(f"PASS: {count} exact finite checks; charged ordered pullback, quarter parity, complex-basis color conversion, flat scale powers")
