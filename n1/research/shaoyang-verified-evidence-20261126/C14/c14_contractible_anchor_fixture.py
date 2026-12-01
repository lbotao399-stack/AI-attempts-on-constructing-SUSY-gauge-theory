"""Exact compact SU2 rotations, actual 3^4 paths and weighted-gap prerequisites."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
N=3
zero=(0,0,0,0)
I=(1,1,1)
R1=(1,-1,-1) # Ad(exp(pi T1))
R2=(-1,1,-1)
def step(x,i,s=1):
    return tuple((v+s*(j==i))%N for j,v in enumerate(x))
def walk(x,steps):
    edges=[]
    h=I
    for i,s in steps:
        y=step(x,i,s)
        edge=(x if s==1 else y,i)
        adj=links.get(edge,I)
        sign=-1 if i==0 and edge[0][0]==N-1 else 1
        h=tuple(u*v*sign for u,v in zip(h,adj))
        edges.append(edge)
        x=y
    return x,h,edges
def square(i,j):
    return [(i,1),(j,1),(i,-1),(j,-1)]
links={(step(zero,0),1):R1,(step(zero,2),3):R2}
loops=[walk(zero,square(i,j)) for i,j in [(0,1),(2,3)]]
assert all(x==zero and len(set(l))==4 for x,h,l in loops)
assert not set(loops[0][2])&set(loops[1][2])
assert [h for _,h,_ in loops]==[R1,R2]
assert tuple(sum((1-h[j])**2 for _,h,_ in loops) for j in range(3))==(4,4,8)
cs=Counter(); R=0
sites=list(product(range(N),repeat=4))
for x in sites:
    y,_,l=walk(x,[(i,-1) for i in reversed(range(4)) for _ in range(x[i])])
    assert y==zero and len(set(l))==len(l)
    cs.update(l)
    R=max(R,len(l))
cl=max(Counter(e for _,_,l in loops for e in l).values())*len(sites)
cp=max(cs.values())
gap=1/(4*(R*cp+F(4*cl,4)))
assert (R,cp,cl,gap)==(8,54,81,F(1,2052))
links[(step(zero,2),3)]=R1
assert tuple(sum((1-h[j])**2 for h in (walk(zero,square(0,1))[1],walk(zero,square(2,3))[1])) for j in range(3))==(0,8,8)
assert walk(zero,[(0,1)]*N)[1]==(-1,-1,-1)  # original signed seam
print("PASS exact compact loops diag(4,4,8), signed seam, congestion (8,54,81), gap 1/2052")
