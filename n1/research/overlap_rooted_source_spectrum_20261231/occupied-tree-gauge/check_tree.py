"""Exact finite Q8 source checks only. No continuum/Haar estimator."""
from itertools import product
from random import Random

def mul(a,b):
    sa,ia=a
    sb,ib=b
    if ia==0:return sa*sb,ib
    if ib==0:return sa*sb,ia
    if ia==ib:return -sa*sb,0
    return sa*sb*(1 if (ia,ib) in {(1,2),(2,3),(3,1)} else -1),6-ia-ib
one=(1,0)
def inv(a):return a if a[1]==0 else (-a[0],a[1])
def prod(xs):
    out=one
    for a in xs:out=mul(out,a)
    return out
rng=Random(1523)
Q=list(product((-1,1),range(4)))
counts=dict(tree=0,free=0,coarse=0,fine=0,plaquettes=0,replica=0)
wrong=0
for N in range(1,6):
    n=2*N
    coarse=list(product(range(N),repeat=4))
    fine=list(product(range(n),repeat=4))
    edges=[(x,j) for x in fine for j in range(4)]
    def step(x,j,k=1):return tuple((a+(k if i==j else 0))%n for i,a in enumerate(x))
    def root(x):return tuple((2*a+1)%n for a in x)
    def cell(x):
        r=tuple((a-1)%n for a in x)
        return tuple(a//2 for a in r),tuple(a%2 for a in r)
    def tree(e):
        x,i=e
        b=cell(x)[1]
        return b[i]==0 and all(b[j]==0 for j in range(i+1,4))
    first={(x,i):(root(x),i) for x in coarse for i in range(4)}
    second={(x,i):(step(root(x),i),i) for x in coarse for i in range(4)}
    T={e for e in edges if tree(e)}
    S=set(second.values())
    F=set(edges)-T-S
    assert len(T)==15*N**4 and len(F)==45*N**4 and len(S)==4*N**4
    assert set(first.values())<=T and not T&S
    U={e:rng.choice(Q) for e in edges}
    V={e:mul(U[first[e]],U[second[e]]) for e in first}
    def frame(x):
        z,b=cell(x)
        cur=root(z);g=one
        for i in range(4):
            if b[i]:
                assert (cur,i) in T
                g=mul(g,U[cur,i])
                cur=step(cur,i)
        assert cur==x
        return g
    G={x:frame(x) for x in fine}
    def gauge(e):
        x,i=e
        return prod([G[x],U[e],inv(G[step(x,i)])])
    Ug={e:gauge(e) for e in edges}
    Uf={e:(one if e in T else Ug[e]) for e in set(edges)-S}
    for e,q in second.items():Uf[q]=V[e]
    assert Uf==Ug
    assert all(Uf[e]==one for e in T)
    assert all(mul(Uf[first[e]],Uf[second[e]])==V[e] for e in first)
    # Inverting the wrong endpoint gives a genuinely wrong transform.
    wrong+=sum(prod([inv(G[x]),U[e],G[step(x,i)]])!=Uf[e] for e in F for x,i in [e])
    def plaquette(W,x,i,j):
        return prod([W[x,i],W[step(x,i),j],inv(W[step(x,j),i]),inv(W[x,j])])
    for x in coarse:
        z=root(x)
        for i in range(4):
            for j in range(i+1,4):
                e=(step(z,j),i)
                assert e in F
                assert plaquette(U,z,i,j)==plaquette(Uf,z,i,j)==inv(Uf[e])
                assert plaquette(Uf,z,j,i)==Uf[e]
                counts['plaquettes']+=2
    replica={e:one if e in T else (V[(cell(e[0])[0],e[1])] if cell(e[0])[1][e[1]] else one) for e in set(edges)-S}
    replica.update({q:V[e] for e,q in second.items()})
    assert all(replica[e]==(V[(cell(e[0])[0],e[1])] if cell(e[0])[1][e[1]] else one) for e in edges)
    assert all(mul(replica[first[e]],replica[second[e]])==V[e] for e in first)
    counts['replica']+=len(edges)
    counts['coarse']+=len(first)
    counts['fine']+=len(edges)
    counts['tree']+=len(T)
    counts['free']+=len(F)
print(counts)
print("wrong gauge endpoint inversion rejected in",wrong,"Q8 free-link cases")
assert wrong>0
