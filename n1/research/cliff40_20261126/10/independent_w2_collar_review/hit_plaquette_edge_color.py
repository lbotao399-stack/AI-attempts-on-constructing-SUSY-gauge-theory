"""Exact edge-read graph coloring for elementary plaquettes in four dimensions."""
from itertools import combinations,product
from math import log10

colors=[{(0,1),(2,3)},{(0,2),(1,3)},{(0,3),(1,2)}]
ORI=list(combinations(range(4),2))
zero=(0,)*4
def step(x,d):
    return x[:d]+(x[d]+1,)+x[d+1:]
def edges(x,o):
    i,j=o
    return {(x,i),(x,j),(step(x,i),j),(step(x,j),i)}
def color(x,o):
    i,j=o
    return 2*next(k for k,m in enumerate(colors) if o in m)+(x[i]+x[j])%2
def incidence(x,o):
    n=sum(x[i]%3==2 for i in o)
    return 3**(4-n)*2**n
def adjacent(x,o):
    A=edges(x,o)
    ans=[]
    for d in product(range(-1,2),repeat=4):
        y=tuple(a+b for a,b in zip(x,d))
        for t in ORI:
            if (x,o)!=(y,t) and A&edges(y,t):
                assert len(A&edges(y,t))==1
                ans.append((y,t))
    return ans

# A period-six residue cell exercises both mod 2 coloring and mod 3 species.
for x in product(range(6),repeat=4):
    for o in ORI:
        near=adjacent(x,o)
        assert len(near)==20 and len(set(near))==20
        assert all(color(y,t)!=color(x,o) for y,t in near)
bond=(zero,0)
clique=[(x,o) for x in product(range(-1,2),repeat=4) for o in ORI if bond in edges(x,o)]
assert len(clique)==6 and len({color(x,o) for x,o in clique})==6
Dw=6545663
print("share-edge degree: 20; six colors, optimal by six-plaquette bond clique")
print("incidences m of clique:",[incidence(x,o) for x,o in clique])
print("log10 p at A=0: all-joint", -log10(4*Dw),
      "edge-disjoint joint", -6*log10(4*Dw),
      "patch-disjoint conditional", -256*log10(4*2224))
print("edge-disjoint sufficient p", (4*Dw)**-6)
