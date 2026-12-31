"""Exact SU2 clover crossing jets and local covariance/scale controls."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import factorial
import sympy as s
R=Random(143208); I=s.I; Id=s.eye(2); Z=s.zeros(2)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
T=[-I*p/2 for p in pauli]
pairs=list(combinations(range(4),2))
def step(x,i,sgn,n):
    y=list(x); y[i]=(y[i]+sgn)%n; return tuple(y)
def loops(x,i,j,n):
    directions=[[(i,1),(j,1),(i,-1),(j,-1)],
                [(j,1),(i,-1),(j,-1),(i,1)],
                [(i,-1),(j,-1),(i,1),(j,1)],
                [(j,-1),(i,1),(j,1),(i,-1)]]
    paths=[]
    for ds in directions:
        y=x; path=[]
        for a,sgn in ds:
            if sgn>0: path.append((y,a,sgn)); y=step(y,a,1,n)
            else: y=step(y,a,-1,n); path.append((y,a,sgn))
        assert y==x; paths.append(path)
    return paths
geo=0
for L in [3,5,7,9]:
    n=2*L
    for i,j in combinations([1,2,3],2):
        for xbase in product([0,1],repeat=2):
            x=[0]*4; x[i]=L-1+xbase[0]*L; x[j]=L-1+xbase[1]*L;x=tuple(x)
            e=(step(x,j,1,n),i);f=(step(x,i,1,n),j)
            paths={p:loops(x,*p,n) for p in pairs}
            for edge,sgn in [(e,-1),(f,1)]:
                hits=[(p,k,t) for p,ps in paths.items() for k,q in enumerate(ps) for y,a,t in q if (y,a)==edge]
                assert hits==[((i,j),0,sgn)]
                u,a=edge;v=step(u,a,1,n)
                assert tuple(z//L for z in u)!=tuple(z//L for z in v)
            geo+=1

# Exact formal bivariate noncommuting matrix Taylor through degree three.
def padd(a,b):
    c=dict(a)
    for p,M in b.items():c[p]=c.get(p,Z)+M
    return c
def pmul(a,b):
    c={}
    for (i,j),M in a.items():
        for (k,l),N in b.items():
            if i+j+k+l<=3:c[i+k,j+l]=c.get((i+k,j+l),Z)+M*N
    return c
def expvar(A,axis):
    return {(k,0) if axis==0 else (0,k):A**k/factorial(k) for k in range(4)}
def simp(M):return M.applyfunc(s.expand)
jets=0
for a,b in product(range(3),repeat=2):
    if a==b:continue
    P=pmul(expvar(T[b],1),expvar(-T[a],0))
    Pi=pmul(expvar(T[a],0),expvar(-T[b],1))
    for deg,M in [((1,1),(T[a]*T[b]-T[b]*T[a])/8),((1,0),-T[a]/4),((3,0),T[a]/96)]:
        assert simp((P[deg]-Pi[deg])/8-M)==Z
        jets+=1
    assert simp(T[a]*T[b]-T[b]*T[a])!=Z
print('actual crossing clover incidence and exact physical jets:',geo,jets)

# Exact rational group elements and conjugation of all homogeneous
# terms, through cubic, including noncommuting path factors.
def unit():
    # rational S^3 point by stereographic projection
    z=[s.Rational(R.randrange(-3,4),R.randrange(1,6)) for i in range(3)]
    v=sum(x*x for x in z); c=(1-v)/(1+v)
    return c*Id+sum((2*z[j]/(1+v)*I*pauli[j] for j in range(3)),Z)
def homogeneous(factors,k):
    out=Z
    for ex in product(range(k+1),repeat=len(factors)):
        if sum(ex)!=k:continue
        m=Id
        for A,j in zip(factors,ex):m=m*A**j/factorial(j)
        out+=m
    return simp(out)
for _ in range(40):
    U=unit();Ui=U.conjugate().T
    assert simp(U*Ui)==Id
    factors=[sum((s.Rational(R.randrange(-3,4),7)*v for v in T),Z) for j in range(4)]
    conj=[simp(U*A*Ui) for A in factors]
    for k in [1,2,3]:
        assert simp(homogeneous(conj,k)-U*homogeneous(factors,k)*Ui)==Z
        assert simp(homogeneous([-a for a in conj[::-1]],k)-U*homogeneous([-a for a in factors[::-1]],k)*Ui)==Z
print('exact homogeneous forward/inverse common-root covariance:',40*3*2)

# Gauge transport alignment on a noncommuting square, arbitrary link
# fields and arbitrary local gauge h, with explicit chosen root paths.
for _ in range(80):
    U=[unit() for j in range(4)];h=[unit() for j in range(4)]
    def inv(g):return g.conjugate().T
    def prod(xs):
        z=Id
        for x in xs:z=simp(z*x)
        return z
    U2=[simp(h[j]*U[j]*inv(h[(j+1)%4])) for j in range(4)]
    k=[prod(U[:j]) for j in range(4)];k2=[prod(U2[:j]) for j in range(4)]
    a=[simp(k[j]*U[j]*inv(k[(j+1)%4])) for j in range(4)]
    a2=[simp(k2[j]*U2[j]*inv(k2[(j+1)%4])) for j in range(4)]
    assert all(simp(a2[j]-h[0]*a[j]*inv(h[0]))==Z for j in range(4))
    assert simp(prod(a)-prod(U))==Z
print('actual root alignment gauge covariance and loop preservation:',80)

# Exact donor scaled radius and original physical Air grades.
for _ in range(400):
    z=F(R.randrange(1,30),1);g=2*z**(-8);U=z**(-7);eps=g/2
    assert U/g==z/2 and U**2/g==z**(-6)/2 and U**4/g==z**(-20)/2
    h=F(R.randrange(1,12),7);rho=F(R.randrange(1,10),5)
    p=F(R.randrange(1,50),11)
    for k in range(1,4):assert rho*h*(eps*p)**k/g==rho*h*eps**(k-1)*p**k/2
    # exact full cutoff restoration, no deletion of low or complement
    a,b,c,d=[F(R.randrange(-20,21),9) for j in range(4)];chi=F(R.randrange(0,11),10)
    assert chi*(a+b+c)+chi*(d-a-b-c)+(1-chi)*d==d
print('donor scaled jets, physical grades and cutoff algebra:',400)
