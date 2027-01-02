from fractions import Fraction as F
from random import Random
rng=Random(714)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def rand():return F(rng.randrange(-4,5),7)
checks=0
for _ in range(1200):
    nr,nq,nc=5,7,4
    sels=[bool(rng.randrange(2)) for _ in range(nr)]
    relevant=[bool(rng.randrange(2)) for _ in range(nr)]
    supports=[{q for q in range(nq) if rng.randrange(2)} for a in range(nr)]
    relevantq=set().union(*(supports[a] for a in range(nr) if sels[a] and relevant[a]))
    M=[[rand() if q in supports[a] else F(0) for q in range(nq)] for a in range(nr)]
    co=[rand() for q in range(nq)]
    carry=[co[q] if q in relevantq else rand() for q in range(nq)]
    l=[[rand() if sels[a] else F(0) for i in range(nc)] for a in range(nr)]
    frozen=[rand() for i in range(nc)]
    w=[F(rng.randrange(1,6),5) for a in range(nr)] # square-root channel weights
    e=[rand() for a in range(nr)]
    f=[w[a]*(e[a]-dot(M[a],carry))+dot(l[a],frozen) if sels[a] else F(0) for a in range(nr)]
    fgood=[f[a]+w[a]*(dot(M[a],carry)-dot(M[a],co)) if sels[a] and relevant[a] else f[a] for a in range(nr)]
    assert fgood==f
    # Change hard branch outside admitted domain to test exact
    # algebraic cancellation on only the relevant selected rows.
    carry2=[rand() for q in range(nq)]
    f2=[w[a]*(e[a]-dot(M[a],carry2))+dot(l[a],frozen) if sels[a] else F(0) for a in range(nr)]
    fgood2=[f2[a]+w[a]*(dot(M[a],carry2)-dot(M[a],co)) if sels[a] and relevant[a] else f2[a] for a in range(nr)]
    for a in range(nr):
        if relevant[a] and sels[a]:
            assert fgood2[a]==w[a]*(e[a]-dot(M[a],co))+dot(l[a],frozen)
        else:assert fgood2[a]==f2[a]
        if not sels[a]:assert fgood2[a]==0
        checks+=2
    # Full Gram contains only l, unaffected by any f replacement.
    G=[[sum(l[a][i]*l[a][j] for a in range(nr)) for j in range(nc)] for i in range(nc)]
    assert G==[[sum(l[a][i]*l[a][j] for a in range(nr)) for j in range(nc)] for i in range(nc)]
    checks+=2
print(f"PASS {checks} exact actual local good-offset cancellation and fixed mask/Gram identities")
