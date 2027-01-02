"""Exact finite support/Used factoring and actual-root radius diagnostics."""
import random,itertools
from fractions import Fraction
rng=random.Random(512)
def components(nodes,edge):
    parent={x:x for x in nodes}
    def root(x):
        if parent[x]!=x:parent[x]=root(parent[x])
        return parent[x]
    for a,b in itertools.combinations(nodes,2):
        if edge(a,b):parent[root(a)]=root(b)
    return {frozenset(x for x in nodes if root(x)==root(a)) for a in nodes}
def union(sets):
    return set().union(*sets)
for _ in range(500):
    sites=list(range(50));O=list(range(8));P=list(range(8,26))
    R={o:set(rng.sample(sites,rng.randrange(1,8))) for o in O}
    A={p:set(rng.sample(sites,rng.randrange(0,5))) for p in P}
    I={p:set(rng.sample(O,rng.randrange(0,3))) for p in P}
    small={**R,**A}
    big={**R,**{p:A[p]|union(R[o] for o in I[p]) for p in P}}
    def edge(a,b):return bool(small[a]&small[b]) or (a in I and b in I[a]) or (b in I and a in I[b])
    C=components(O+P,edge)
    assert C==components(O+P,lambda a,b:bool(big[a]&big[b]))
    # Exact distributive own-window closure on fixed raw read set.
    window={x:set(rng.sample(range(130),rng.randrange(1,9))) for x in sites}
    for c in C:
        assert union(big[x] for x in c)==union(small[x] for x in c)
        assert union(window[x] for x in union(big[x] for x in c))==union(window[x] for x in union(small[x] for x in c))
# Demonstrate why remote replicated owner support cannot be a local path hit.
for n in (10,100,1000):
    Os={0:set(range(n))}
    assert sum(0 in (set([p])|Os[0]) for p in range(n))==n
    assert sum(0 in set([p]) for p in range(n))==1
# Centered actual periodic hard/soft projection endpoints and ball cardinal.
for L,M in ((3,2),(3,5),(5,7),(7,5),(9,6)):
    N=L*M
    def hard(x):return ((x+2*N-1)//2)%N
    def soft(x):return ((x+(L-1)//2)//L)%M
    for x in range(2*N):
        a,b=soft(hard(x)),soft(hard((x+1)%(2*N)))
        assert min((a-b)%M,(b-a)%M)<=1
    for R in range(M+3):
        assert sum(min(x,M-x)<=R for x in range(M))**4<= (2*R+1)**4
# Exact graph degree color component bound for fixed k, signed coordinates
for k in (1,2):
    for _ in range(150):
        B={(a,e):Fraction(rng.randrange(-10,11),rng.randrange(1,12)) for a in itertools.product(range(3),repeat=k) for e in range(3)}
        vals=[[Fraction(rng.randrange(-10,11),10) for i in range(3)] for q in range(k)]
        endpoint=[Fraction(rng.randrange(-10,11),10) for e in range(3)]
        # every actual quaternion/Ad entry <=1; independent samples enlarge domain
        z=sum(B[a,e]*endpoint[e]*__import__('math').prod(vals[q][a[q]] for q in range(k)) for a,e in B)
        assert abs(z)<=sum(abs(v) for v in B.values())
print('PASS 500 exact owner-factored graphs and Used unions; remote duplicate counterexample; 5 true periodic parent/ball cases; 300 exact color products')
