from fractions import Fraction as F
from itertools import combinations, product
from random import Random

def pf(A):
    n=len(A)
    if n==0:return F(1)
    if n%2:return F(0)
    return sum((-1)**(j+1)*A[0][j]*pf([[A[i][k] for k in range(1,n) if k!=j] for i in range(1,n) if i!=j])
               for j in range(1,n) if A[0][j])

cycles=0
for n in range(2,9):
    # Slots ordered a_i,b_i at each site; local source x_i a_i b_i.
    C=[[F(0) for _ in range(2*n)] for _ in range(2*n)]
    for i in range(n):
        j=(i+1)%n
        C[2*i][2*j+1]=1
        C[2*j+1][2*i]=-1
    moments={}
    for mask in range(1<<n):
        I=[2*i+c for i in range(n) if mask&(1<<i) for c in [0,1]]
        val=pf([[C[i][j] for j in I] for i in I])
        target=F(1) if mask==0 else F((-1)**(n-1)) if mask==(1<<n)-1 else F(0)
        assert val==target,(n,mask,val,target)
        moments[mask]=val
        cycles+=1
    # Nilpotent unit inverse and log: only complete degree n survives.
    nonconst={i:v for i,v in moments.items() if i and v}
    assert len(nonconst)==1 and next(iter(nonconst))==(1<<n)-1
    assert all(i&j for i in nonconst for j in nonconst) # squared vanishes
    assert abs(next(iter(nonconst.values())))*F(3,2)**n>1

# Repeated coordinate lists with rational unit-vector PSD Schur masks.
# Underlying real skew C is direct sum standard symplectic pairs, op norm1.
rng=Random(143)
u=[(F(1),F(0)),(F(0),F(1)),(F(3,5),F(4,5)),(F(3,5),F(-4,5))]
def c(i,j):
    return F(1) if i%2==0 and j==i+1 else F(-1) if j%2==0 and i==j+1 else F(0)
for _ in range(500):
    n=2*rng.randrange(1,6)
    I=[rng.randrange(8) for _ in range(n)]
    U=[rng.choice(u) for _ in range(n)]
    C=[[c(I[i],I[j])*sum(x*y for x,y in zip(U[i],U[j])) for j in range(n)] for i in range(n)]
    assert abs(pf(C))<=1
# Naive op-norm bound under duplicated rows fails: all-ones cross block has
# singular value n, though Pf=0 for n>1. Exact row action demonstrates it.
for n in range(2,10):
    A=[[F(int(i<n and j>=n)-int(i>=n and j<n)) for j in range(2*n)] for i in range(2*n)]
    v=[F(0)]*n+[F(1)]*n
    Av=[sum(x*y for x,y in zip(row,v)) for row in A]
    assert sum(x*x for x in Av)==n*n*sum(x*x for x in v)
    assert pf(A)==0

# Owner bound: choose at most one of several atom options per owner.
# Actual compatibility can only reduce this nonnegative product.
for t in range(64):
    opts=[[F(rng.randrange(1,9),10) for _ in range(rng.randrange(1,4))] for _ in range(4)]
    total=sum((__import__('functools').reduce(lambda a,b:a*b,vs,F(1))) for vs in product(*[[F(1)]+r for r in opts]))
    rhs=__import__('functools').reduce(lambda a,b:a*b,[1+sum(r) for r in opts],F(1))
    assert total==rhs
print(f'PASS: {cycles} exact periodic cycle Pfaffian minors, 500 repeated-coordinate PSD Gram-mask controls, 8 naive-op duplicate negatives, 64 exact owner sums')

# Stronger accretive witnesses (finite exact determinant/control, not physics).
import sympy as sy
from math import factorial
def stir(n,k):
    if n==0:return int(k==0)
    if k<=0:return 0
    return stir(n-1,k-1)+k*stir(n-1,k)
strong=0
for n in range(2,8):
    T=sy.zeros(n)
    for i in range(n): T[i,(i+1)%n]=1
    s0=F(1); t=F(1,4); sg=(-1)**(n-1)
    P=sy.eye(n)+sy.Rational(1,4)*T
    for k in range(n+1):
        for I in combinations(range(n),k):
            if not I:continue
            v=P[list(I),list(I)].det()
            target=1+sg*sy.Rational(1,4)**n if k==n else 1
            assert v==target
            strong+=1
    # Finite-range precision witness exact nilpotent relative log coefficient.
    h=sg*t**n;a=h/(1+h)
    # Coeff of full via nilpotent log, group only by subset size (symmetric).
    from math import comb
    v=[F(0)]+[a*(-1)**k for k in range(1,n+1)]
    p=[F(1)]+[F(0)]*n
    out=[F(0)]*(n+1)
    for k in range(1,n+1):
        p=[sum(F(comb(m,j))*p[j]*v[m-j] for j in range(m+1)) for m in range(n+1)]
        out=[x+F((-1)**(k-1),k)*y for x,y in zip(out,p)]
    formula=(-1)**n*sum((-1)**(k-1)*factorial(k-1)*stir(n,k)*a**k for k in range(1,n+1))
    assert out[n]==formula
    if n>=4: assert abs(formula)>=t**n/2
print(f'PASS: {strong} exact accretive diagonal-dressed permutation minors, six finite-range-precision nilpotent Stirling log controls')
