from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(851)
def matadd(A,B):return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def scale(c,A):return tuple(tuple(c*x for x in a) for a in A)
def mm(A,B):return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in zip(*B)) for a in A)
def mv(A,v):return tuple(sum(x*y for x,y in zip(a,v)) for a in A)
def vi(v,w):return tuple(x-y for x,y in zip(v,w))
def va(v,w):return tuple(x+y for x,y in zip(v,w))
def vm(c,v):return tuple(c*x for x in v)
def mzero():return ((F(0),F(0)),(F(0),F(0)))
def randm():return tuple(tuple(F(rng.randint(-7,7),rng.randint(1,5)) for _ in range(2)) for __ in range(2))
def randv():return tuple(F(rng.randint(-8,8),rng.randint(1,4)) for _ in range(2))
def inv(A):
    ((a,b),(c,d))=A
    det=a*d-b*c
    return None if not det else scale(1/det,((d,-b),(-c,a)))
def msum(L):
    x=mzero()
    for A in L:x=matadd(x,A)
    return x
def vsum(L):
    x=(F(0),F(0))
    for v in L:x=va(x,v)
    return x

Ntests=0
for L,m in [(3,1),(3,2),(3,3),(5,1),(5,2)]:
    n=L*m; shifts=(L-1)//2
    # exact actual centered parent plus periodic local residue
    fibers={}
    for x in product(range(n),repeat=4):
        p=tuple(((q+shifts)//L)%m for q in x)
        res=tuple((q+shifts)%L for q in x)
        d=fibers.setdefault(p,{})
        assert res not in d
        d[res]=x
    assert len(fibers)==m**4 and all(len(d)==L**4 for d in fibers.values())
    for _ in range(20):
        p=rng.choice(list(fibers)); children=sorted(fibers[p].values()); k=len(children)
        M=randm()
        while inv(M) is None:M=randm()
        D=randm(); DM=mm(D,M)
        # Unequal actual child map candidates, prescribed exact average only.
        perturb=[randm() for _ in children[:-1]]
        perturb.append(scale(-1,msum(perturb)))
        A=[matadd(DM,E) for E in perturb]
        assert scale(F(1,k),msum(A))==DM
        assert any(Ai!=DM for Ai in A)
        v,z,N=randv(),randv(),randv()
        w=vm(F(1,k),mv(inv(M),vi(v,z)))
        correction=vsum(mv(Ai,w) for Ai in A)
        assert correction==mv(D,vi(v,z))
        # Child residual transformed to parent coefficients, arbitrary actual signed array.
        Q=[randv() for _ in A]
        parentA=va(vsum(Q),N); parentQ=vi(parentA,mv(D,z))
        newG=va(parentQ,mv(D,v))
        direct=va(vsum(va(q,mv(Ai,w)) for q,Ai in zip(Q,A)),N)
        assert direct==newG
        Ntests+=1
print('PASS',Ntests,'exact periodic real child-fiber averaged matrix reentries, genuinely unequal children')
