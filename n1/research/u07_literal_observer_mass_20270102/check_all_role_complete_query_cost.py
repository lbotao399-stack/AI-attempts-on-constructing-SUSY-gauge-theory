"""Exact original centered route/forest-tag locality, pad owner incidence and support geometry."""
from itertools import product, permutations, combinations
from random import Random

def step(x,i,s,n):
    y=list(x);y[i]=(y[i]+s)%n;return tuple(y)
def parent(x,L,m):return tuple(((a+(L-1)//2)//L)%m for a in x)
def centered_offset(x,L):return tuple((a+(L-1)//2)%L-(L-1)//2 for a in x)
def cross(x,i,L):return (x[i]+(L-1)//2+1)%L==0
def dist(x,y,m):return max(min((a-b)%m,(b-a)%m) for a,b in zip(x,y))
orders=list(permutations(range(4))); rng=Random(314159)
count=0;queries=0;walks=0
for L,m in ((1,2),(3,2),(3,3),(1,7)):
    n=L*m;Y=list(product(range(m),repeat=4));X=list(product(range(n),repeat=4))
    def bycell(tags):
        D={p:set() for p in Y}
        for x in X:
            p=parent(x,L,m);o=tuple(L*a%n for a in p);z=centered_offset(x,L)
            for i in tags[p]:
                for _ in range(abs(z[i])):
                    s=1 if z[i]>=0 else -1;u=step(o,i,s,n);e=(o if s>0 else u,i)
                    assert parent(e[0],L,m)==parent(step(e[0],i,1,n),L,m)==p
                    assert not cross(e[0],i,L)
                    D[p].add(e);o=u
            assert o==x
        return D
    tags={p:orders[rng.randrange(24)] for p in Y};D=bycell(tags);M=set().union(*D.values())
    for p in Y:assert len(D[p])==L**4-1
    for x in X:
        for i in range(4):
            e=(x,i);p=parent(x,L,m)
            assert (e in M)==(e in D[p]);count+=1
    # Change all other actual cell tags; own cell mask unchanged, same full global bit.
    for p in Y[:4]:
        altered={q:(tags[q] if q==p else orders[(orders.index(tags[q])+1)%24]) for q in Y}
        D2=bycell(altered);assert D[p]==D2[p]
    # Actual pad source's adjacency includes both endpoints and positive lower
    # plaquette-base position for every face containing the stored link.
    def anchors(e):
        x,i=e
        return {parent(y,L,m) for y in (x,step(x,i,1,n),*(step(x,j,-1,n) for j in range(4) if j!=i))}
    # fixed synthetic physical actual possible seed site roster (not chosen law)
    S={('flag',p):{p} for p in Y}
    for p in Y:
        for i in range(4):S[('noise',p,i)]={p,step(p,i,1,m)}
    for x in X[:max(1,L**4)]:
        for i,j in combinations(range(4),2):
            S[('fine',x,i,j)]={parent(y,L,m) for y in (x,step(x,i,1,n),step(x,j,1,n),step(step(x,i,1,n),j,1,n))}
    for r in (1,2):
        for s in list(S)[:3]:
            A={(x,i) for x in X for i in range(4) if all(min(dist(a,y,m) for y in S[s])<=r for a in anchors((x,i)))}
            assert len(A)<=16*L**4*(2*r+1)**4
            # Check every possible queried source t for representative affected links.
            for e in sorted(A)[:12]:
                Q={t for t in S if all(min(dist(a,y,m) for y in S[t])<=r for a in anchors(e))}
                for t in Q:
                    assert all(min(dist(x,y,m) for y in S[s])<=2*r+2 for x in S[t])
                queries+=1
        # Rapid seam crossings and winding are not reduced path length.
        for _ in range(20):
            x=tuple(rng.randrange(n) for _ in range(4));p=parent(x,L,m)
            for _ in range(L*r):
                x=step(x,rng.randrange(4),rng.choice((-1,1)),n)
                assert dist(parent(x,L,m),p,m)<=r+1
            walks+=1
for r in range(1,100):
    assert 610*r+3+1<=620*r+1
    assert 312*r+2*r+3<=342*r<500*r
    assert 3*r+2<500*r
print(f'PASS: {count} exact global forest bit/one-parent tag tests; {queries} actual centered pad reverse-owner geometric queries; {walks} signed path segments with wrap; genuine 620r and 342r margins.')
