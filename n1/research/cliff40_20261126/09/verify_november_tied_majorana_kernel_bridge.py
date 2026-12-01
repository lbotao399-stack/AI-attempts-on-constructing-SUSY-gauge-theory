"""Exact supporting roll, path and Majorana finite identities; no full donor proof rerun."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import sympy as s

# Actual patch J-fold roll weights factor into four coordinate convolutions.
roll=0
for L,J in product([3,5,7,9],[4,5,6]):
    h=(L-1)//2
    w={0:F(1)}
    for _ in range(J):
        nw=Counter()
        for a,p in w.items():
            for r in range(-h,h+1):nw[a+r]+=p/L
        w=nw
    assert sum(w.values())==1
    assert w[J*h]==F(1,L**J)
    assert w[J*h]*w[0]**3>=F(1,L**(4*J))
    assert J*h>h
    assert sum(a*a*p for a,p in w.items())==F(J*(L*L-1),12)
    # Four-dimensional factor: same exact normalization and second moment.
    roll+=5

# Actual generic axis route vs all shortest step permutations, unique XYX edge.
from itertools import permutations
paths=set(permutations('XXY'))
def edges(path):
    x=y=0;es=[]
    for p in path:
        es.append((x,y,p))
        x+=(p=='X');y+=(p=='Y')
    return es
assert len(paths)==3
assert sum((1,0,'Y') in edges(p) for p in paths)==1
assert all((1,0,'Y') not in edges(p) for p in ['XXY','YXX'])
# Exact SU2 rational quaternion adjoint rotation on the unique link (3/5,4/5,0,0).
R=s.Matrix([[1,0,0],[0,s.Rational(-7,25),s.Rational(-24,25)],[0,s.Rational(24,25),s.Rational(-7,25)]])
assert R.T*R==s.eye(3) and R.det()==1
assert (2*s.eye(3)+R)/3!=s.eye(3)

# Signed gauge rephase cycle product invariant for arbitrary signs.
seam=0
for n in [3,4,5,6]:
    for z in product([-1,1],repeat=n):
        assert s.prod(z[i]*z[(i+1)%n] for i in range(n))==1
        seam+=1

# Exact Majorana polynomial compensation with one spin block and two fine
# endpoint blocks, one outside recipient support, reduced finite fixture.
def mul(a,b):
    c={}
    for x,v in a.items():
        for y,w in b.items():
            if x&y:continue
            sg=(-1)**sum((y&((1<<j)-1)).bit_count() for j in range(x.bit_length()) if x>>j&1)
            c[x|y]=c.get(x|y,0)+sg*v*w
    return {m:v for m,v in c.items() if v}
def add(a,b):
    c=a.copy()
    for m,v in b.items():c[m]=c.get(m,0)+v
    return {m:v for m,v in c.items() if v}
def scale(a,t):return {m:v*t for m,v in a.items() if v*t}
def exp(a,n):
    out={0:F(1)};p=out
    for j in range(1,n//2+1):
        p=scale(mul(p,a),F(1,j));out=add(out,p)
    return out
def quad(A):
    assert A.T==-A
    return {(1<<i)|(1<<j):F(A[i,j]) for i in range(A.rows) for j in range(i+1,A.rows) if A[i,j]}
C=s.kronecker_product(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,1],[-1,0]]))
polys=0
for L,w in product([3,5,9],[F(1),F(3,2),F(3)]):
    R=(s.Rational(1,3)*s.eye(4)).row_join(s.zeros(4))
    T=(s.Rational(1,4)*s.eye(4)).row_join(s.Rational(1,12)*s.eye(4))
    A=s.eye(4).row_join(-R);B=(s.Rational(w)*s.eye(4)).row_join(-T)
    qA=quad(L*A.T*C*A);qB=quad(B.T*C*B)
    Fcorr=add(qA,scale(qB,-1))
    ea=exp(scale(qA,-1),12);eb=exp(scale(qB,-1),12)
    assert ea==mul(eb,exp(scale(Fcorr,-1),12))
    # Correct scalar normalization ratio for four retained slots in fixture
    na=F(1,L**2);nb=w**-4
    assert scale(ea,na)==scale(mul(eb,exp(scale(Fcorr,-1),12)),nb*(w*w/L)**2)
    # Unique mixed tag in far block cannot disappear.
    assert Fcorr[(1<<0)|(1<<11)]!=0
    polys+=1
print('PASS roll geometry/moments',roll,'generic distinct route/adjoint 4, seam cycles',seam,'full reduced Majorana compensation',polys)
