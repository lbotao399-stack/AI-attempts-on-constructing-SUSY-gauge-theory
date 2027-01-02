"""Exact rational algebra checks; no finite sampling claim for analytic source."""
from fractions import Fraction as F
import random,itertools
rng=random.Random(4387)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def scale(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def mul(a,b):
    # physical iPauli basis: iσ_i iσ_j=−δ_ij−ε_ijk iσ_k
    v,w=a[1:],b[1:]
    return (a[0]*b[0]-dot(v,w),*sub(add(scale(a[0],w),scale(b[0],v)),cross(v,w)))
one=(F(1),F(0),F(0),F(0)); zero=scale(0,one)
def invq(a):return (a[0],*neg(a[1:]))
def lie(v):return (F(0),*v)
def comm(a,b):return sub(mul(a,b),mul(b,a))
def e2(a,b):return (one,a,add(b,scale(F(1,2),mul(a,a))))
def p2(x,y):
    return tuple(tuple(sum(mul(x[k],y[j-k])[i] for k in range(j+1)) for i in range(4)) for j in range(3))
def rlie():return lie(tuple(F(rng.randrange(-4,5)) for _ in range(3)))
for _ in range(24):
    A,B,C=rlie(),rlie(),rlie()
    assert p2(e2(A,B),e2(C,zero))==e2(add(A,C),add(B,scale(F(1,2),comm(A,C))))
    assert p2(e2(A,zero),e2(neg(B),neg(C)))==e2(sub(A,B),sub(neg(C),scale(F(1,2),comm(A,B))))
def matvec(m,v):return tuple(dot(row,v) for row in m)
def transpose(m):return tuple(zip(*m))
def solve(m,v):
    a=[list(row)+[w] for row,w in zip(m,v)]
    for i in range(len(a)):
        try:k=next(k for k in range(i,len(a)) if a[k][i])
        except StopIteration:raise ValueError
        a[i],a[k]=a[k],a[i]
        a[i]=list(scale(1/a[i][i],a[i]))
        for k in range(len(a)):
            if k!=i:a[k]=list(sub(a[k],scale(a[k][i],a[i])))
    return tuple(row[-1] for row in a)
def gradpoly(fn,x):
    out=[]
    for i in range(len(x)):
        h=tuple(F(int(j==i)) for j in range(len(x)))
        # exact derivative for degree<=3 by eliminating cubic remainder
        D=lambda k:fn(add(x,scale(k,h)))-fn(sub(x,scale(k,h)))
        out.append((8*D(F(1,2))-D(1))/6)
    return tuple(out)
for _ in range(60):
    L=tuple(tuple(F(rng.randrange(-4,5)) for i in range(3)) for q in range(5))
    LT=transpose(L);H=tuple(tuple(dot(x,y) for y in LT) for x in LT)
    b=tuple(F(rng.randrange(-5,6)) for q in range(5));C=rlie()[1:]
    try:A1=solve(H,neg(matvec(LT,b)))
    except ValueError:continue
    a1=sub(A1,C)
    # exact degree-two arbitrary signed row coefficient
    M=tuple(tuple(tuple(F(rng.randrange(-2,3)) for i in range(3)) for j in range(3)) for q in range(5))
    E1=lambda A:add(matvec(L,A),b)
    E2=lambda A:tuple(dot(A,matvec(Mi,A)) for Mi in M)
    S3=lambda A:dot(E1(A),E2(A))
    U=lambda a:neg(cross(a,C))
    S3rel=lambda a:S3(add(a,C))+dot(matvec(LT,E1(add(a,C))),U(a))
    A2=solve(H,neg(gradpoly(S3,A1)))
    a2=solve(H,neg(gradpoly(S3rel,a1)))
    assert add(a2,U(a1))==A2
# Rational true SU2 coordinates. Mixed stored order uses exact inverse.
def unit():
    q=tuple(F(rng.randrange(-5,6)) for _ in range(3));den=1+dot(q,q)
    return ((2-den)/den,*scale(2/den,q))
for _ in range(60):
    phi=unit();U=[unit() for k in range(7)]
    parents=[0,0,1,2,2,4,5];rev=[rng.randrange(2) for _ in U]
    g={0:phi}
    for x,p in enumerate(parents,1):
        g[x]=mul(g[p],invq(U[x-1]) if rev[x-1] else U[x-1])
        a,b=(x,p) if rev[x-1] else (p,x)
        assert mul(mul(g[a],U[x-1]),invq(g[b]))==one
    assert mul(phi,invq(g[0]))==one
print('PASS 48 exact BCH products, up to 60 full/relative force conversions, 60 rational SU2 Phi tree gauges')
