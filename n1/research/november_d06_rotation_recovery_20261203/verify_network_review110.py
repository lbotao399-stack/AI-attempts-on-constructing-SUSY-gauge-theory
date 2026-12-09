"""R110 independent exact raw private-fiber integration and graph checks."""
from itertools import permutations, product, combinations
from collections import Counter, deque
from fractions import Fraction
from math import prod

P=list(permutations(range(3)))
mul=[[P.index(tuple(a[i] for i in b)) for b in P] for a in P]
inv=[row.index(0) for row in mul]
G=range(6); Q=16
kernels=[[[Q+(-5,-3,-1,1,3,5)[mul[mul[(2*s+e+2)%6][u]][(3*e+s)%6]]
           for u in G] for e in range(4)] for s in range(2)]
assert all(sum(k)==Q*6 for r in kernels for k in r)
def z(a,v,b): return mul[mul[a][v]][inv[b]]
# Pin 0 and 3, private 1, free branch 2 (also has a self-loop).
# Native raw coordinates vs direct analytical path-product convolution.
compressed=[[[sum(row[0][a]*row[1][mul[inv[a]][u]] for a in G)
              for u in G],row[2],row[3]] for row in kernels]
fibers={}; fixtures=0
for raw in product(G,repeat=4):
    i,j,k,l=raw; h=mul[i][j]
    v=[]; alt=[]
    for row,(c,d,e) in zip(kernels,compressed):
        num=sum(row[0][z(0,i,A)]*row[1][z(A,j,B)]*row[2][z(B,k,0)]*row[3][z(B,l,B)]
                for A in G for B in G)
        other=sum(c[z(0,h,B)]*d[z(B,k,0)]*e[z(B,l,B)] for B in G)
        assert num==other
        v.append(num);alt.append(other)
    # Real signed vacuum (-1,1) on prior (1/9,8/9);
    # numerator (4,-2), base score -12/7; both are independent of every draw.
    den=8*v[1]-v[0]; assert den>0
    ratio=Fraction(4*v[0]-16*v[1],den)
    observed=(tuple(v),ratio)
    assert fibers.setdefault((h,k,l),observed)==observed
    fixtures+=1
assert len(fibers)==6**3 and len(set(score for _,score in fibers.values()))>1
assert all(sum(y[0][s] for y in fibers.values())==6**3*36*Q**4 for s in [0,1])
print('raw private-fiber + branch-loop signed score mixtures:',fixtures,'product tuples:',len(fibers))

# Exhaustive non-simple graph family. Compute minimum surviving size
# independently of girth or pin separation. Leaf criterion need only be necessary
# for S3 nonzero; this combinatorial existence check concerns admissible supports.
V=range(3); E=[(0,0),(1,1),(2,2),(0,1),(0,1),(0,2),(1,2)]; inf=100
def dist(edges,a,b):
    if a==b:return 0
    known={a}; q=deque([(a,0)])
    while q:
        u,d=q.popleft()
        for x,y in edges:
            if x==u:v=y
            elif y==u:v=x
            else:continue
            if v==b:return d+1
            if v not in known:known.add(v);q.append((v,d+1))
    return inf
def connected(S):
    return all(dist(S,*[S[0][0],x])<inf for e in S for x in e)
def girth(es):
    return min([inf]+[1+dist(es[:j]+es[j+1:],a,b) for j,(a,b) in enumerate(es)])
total=0
for graph in range(1<<len(E)):
    es=[e for j,e in enumerate(E) if graph>>j&1]; m=len(es)
    Delta=max([2]+list(Counter(x for e in es for x in e).values()))
    co=[]
    for mask in range(1,1<<m):
        s=[e for j,e in enumerate(es) if mask>>j&1]
        if connected(s):co.append((s,Counter(v for e in s for v in e)))
    counts=Counter(len(s) for s,d in co)
    assert all(count<=m*(2*Delta)**(2*(n-1)) for n,count in counts.items())
    for mask in range(8):
        pins=[v for v in V if mask>>v&1]
        predicted=min([girth(es)]+[dist(es,a,b) for a,b in combinations(pins,2)])
        admissible=min([inf]+[len(s) for s,d in co if all(k!=1 or v in pins for v,k in d.items())])
        assert predicted==admissible,(es,pins,predicted,admissible)
        total+=1
print('multigraph/terminal-set minimum non-pruned support checks:',total)
