"""Independent finite periodic max metric check of the root-hit cover estimate."""
from itertools import product,combinations
from random import Random
rng=Random(207)
def dist(x,y,N):return max(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
def connected(items,near):
    if not items:return False
    seen={next(iter(items))}
    while True:
        nex=seen|{y for y in items if any(near(x,y) for x in seen)}
        if nex==seen:return len(seen)==len(items)
        seen=nex
cases=0
for N,dim in [(7,2),(5,4),(9,1)]:
    sites=list(product(range(N),repeat=dim))
    for B in [0,1,2]:
        balls={x:{y for y in sites if dist(x,y,N)<=B} for x in sites}
        for _ in range(30):
            D=set(rng.sample(sites,rng.randrange(1,min(8,len(sites))+1)))
            union=set().union(*(balls[x] for x in D))
            # Connectivity equivalence by actual adjacent site graph.
            # Build direct neighbor relation with offsets in {-1,0,1}^dim.
            seen={next(iter(union))};stack=list(seen);offsets=list(product([-1,0,1],repeat=dim))
            while stack:
                x=stack.pop()
                for u in offsets:
                    y=tuple((a+b)%N for a,b in zip(x,u))
                    if y in union and y not in seen:seen.add(y);stack.append(y)
            c_union=len(seen)==len(union)
            c_centers=connected(D,lambda x,y:dist(x,y,N)<=2*B+1)
            assert c_union==c_centers
            if c_union:
                for _ in range(20):
                    x,y=rng.sample(list(union),2) if len(union)>1 else (next(iter(union)),)*2
                    assert dist(x,y,N)<=2*B+(len(D)-1)*(2*B+1)
                    cases+=1
            cases+=1
        origin=(0,)*dim
        for r in range(1,N+1):
            assert len([s for s in sites if dist(s,origin,N)==r])<=(2*r+1)**dim-(2*r-1)**dim
            cases+=1
print('PASS',cases,'periodic union connectedness, diameter and shell-count checks.')
