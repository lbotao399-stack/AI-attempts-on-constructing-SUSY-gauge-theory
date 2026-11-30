from itertools import combinations, product
from random import Random
from fractions import Fraction as Q
import sympy as S

I=S.I
s1=S.Matrix([[0,1],[1,0]])
s2=S.Matrix([[0,-I],[I,0]])
s3=S.diag(1,-1)
eps=I*s2
C=S.kronecker_product(s1,eps)
g=[S.kronecker_product(s3,S.eye(2))]+[-S.kronecker_product(s2,s) for s in [s1,s2,s3]]
planes=list(combinations(range(4),2))
biv=[g[i]*g[j] for i,j in planes]
for G in g:
    assert G.H==G and C*G*C.inv()==-G.T
for k,B in enumerate(biv):
    assert B.H==-B and C*B*C.inv()==-B.T
    for l,D in enumerate(biv):
        assert S.trace(B*D)==(-4 if k==l else 0)

rng=Random(1984)
spin=0
for _ in range(16):
    f=[rng.randrange(-4,5) for _ in planes]
    H=sum((a*b for a,b in zip(f,biv)),S.zeros(4))
    V=S.Matrix(4,4,[rng.randrange(-3,4)+I*rng.randrange(-3,4) for _ in range(16)])
    P=(V.H*V+S.eye(4)).applyfunc(S.expand)
    R=S.Matrix(4,4,[rng.randrange(-2,3)+I*rng.randrange(-2,3) for _ in range(16)])
    A=(P+(R-R.H)/2).applyfunc(S.expand)
    for r in range(4):
        B=H*g[r]
        assert (C.inv()*B.T*C+B.H).applyfunc(S.simplify)==S.zeros(4)
        tr=S.re(S.expand(S.trace(B*A*C.inv()*B.T*C))).expand()
        rhs=-S.expand(S.trace(P*B.H*B))
        assert S.simplify(tr-rhs)==0
        assert tr<=-4*sum(x*x for x in f)
        spin+=1

# Exact harmonic clover products through degree two in SU(2) quaternions.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,s):return tuple(s*x for x in a)
def mul(a,b):
    x,y,z,w=a;t,u,v,s=b
    return (x*t-y*u-z*v-w*s,x*u+y*t+z*s-w*v,x*v-y*s+z*t+w*u,x*s+y*v-z*u+w*t)
one=(Q(1),Q(0),Q(0),Q(0)); zero=(Q(0),)*4
def poly_mul(a,b):
    return [tuple(sum(mul(a[i],b[k-i])[j] for i in range(k+1)) for j in range(4)) for k in range(3)]
def exp2(h,s=1):
    return [one,scale(h,s),scale(mul(h,h),Q(1,2))]
clover=0
for _ in range(128):
    X=(Q(0),)+tuple(Q(rng.randrange(-3,4)) for _ in range(3))
    Y=(Q(0),)+tuple(Q(rng.randrange(-3,4)) for _ in range(3))
    comm=add(mul(X,Y),scale(mul(Y,X),-1))
    paths=[[(X,1),(Y,1),(X,-1),(Y,-1)],
           [(Y,1),(X,-1),(Y,-1),(X,1)],
           [(X,-1),(Y,-1),(X,1),(Y,1)],
           [(Y,-1),(X,1),(Y,1),(X,-1)]]
    for path in paths:
        p=[one,zero,zero]
        for h,s in path:p=poly_mul(p,exp2(h,s))
        assert p[0]==one and p[1]==zero and p[2]==comm
        clover+=1

# Cubic Wilson HH-T term cancels exactly on periodic 4D additive curl.
def vecadd(a,b):return tuple(x+y for x,y in zip(a,b))
def vecsub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
cubes=0
for N in [3,4,5]:
    sites=list(product(range(N),repeat=4))
    X={(x,d):tuple(rng.randrange(-7,8) for _ in range(3)) for x in sites for d in range(4)}
    H=[tuple(rng.randrange(-4,5) for _ in range(3)) for _ in range(4)]
    def shift(x,d):return tuple((q+int(i==d))%N for i,q in enumerate(x))
    for mu,nu in planes:
        total=0
        for x in sites:
            dT=vecsub(vecadd(X[x,mu],X[shift(x,mu),nu]),vecadd(X[shift(x,nu),mu],X[x,nu]))
            total+=dot(dT,cross(H[mu],H[nu]))
        assert total==0
        cubes+=1

# Wick exact moment of squared harmonic commutator for arbitrary PD
# covariance on 6 coordinates. Positive expected norm by full support.
gauss=0
for _ in range(64):
    R=[[rng.randrange(-2,3) for _ in range(6)] for _ in range(6)]
    A=[[sum(R[k][i]*R[k][j] for k in range(6))+int(i==j) for j in range(6)] for i in range(6)]
    def moment(i,j,k,l):
        return A[i][j]*A[k][l]+A[i][k]*A[j][l]+A[i][l]*A[j][k]
    q=0
    for i,j in [(1,2),(2,0),(0,1)]:
        q+=moment(i,3+j,i,3+j)+moment(j,3+i,j,3+i)-2*moment(i,3+j,j,3+i)
    assert q>0
    gauss+=1
print(f'PASS: {spin} exact physical Clifford trace-sign checks; {clover} rational clover loop BCHs; {cubes} periodic cubic harmonic cancellations; {gauss} nondegenerate correlated Gaussian commutator moments')
