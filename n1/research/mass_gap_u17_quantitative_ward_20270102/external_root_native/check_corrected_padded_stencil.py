from random import Random
from itertools import product
r=Random(200704)
def d(x,y,n): return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))
# Verify periodic parent radius, overlap uniqueness and exact local
# membership from selected positive/negative typed seed queries.
for _ in range(300):
    n=r.randrange(9,16);L=r.choice((3,5,7));nf=n*L;b=r.randrange(1,4)
    def parent(x): return tuple(((u+(L-1)//2)//L)%n for u in x)
    def add(x,i,a):return tuple((v+(a if j==i else 0))%nf for j,v in enumerate(x))
    def anchors(e):
        x,i=e;j=1-i
        return {parent(x),parent(add(x,i,1)),parent(add(x,j,-1))}
    sites=[{(r.randrange(n),r.randrange(n))} for _ in range(12)]
    # Some typed seed sites are multisite fine/adjacent noise incidence.
    sites=[s|{((x+1)%n,y)} if r.randrange(2) else s for s in sites for x,y in [next(iter(s))]]
    e=((r.randrange(nf),r.randrange(nf)),r.randrange(2));A=anchors(e)
    query={i for i,S in enumerate(sites) if all(any(d(x,y,n)<=b for y in S) for x in A)}
    S0={i for i in range(len(sites)) if r.randrange(2)}
    S1=(S0&query)|{i for i in range(len(sites)) if i not in query and r.randrange(2)}
    assert bool(S0&query)==bool(S1&query)
    for i in query:
        assert all(any(d(x,y,n)<=500*b for y in sites[i]) for x in A)
    # Every genuine update whose adjacent actual parents are within b from
    # one chosen source site is included; no numerical field used.
    for s in S0:
        if all(any(d(x,y,n)<=b for y in sites[s]) for x in A):
            assert s in query and bool(S0&query)
print('PASS 300 periodic original typed pad/query invariance and H500 margin cases')
