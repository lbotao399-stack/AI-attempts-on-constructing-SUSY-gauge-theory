from random import Random
from fractions import Fraction as F
r=Random(20270102)
# Exact noncommutative affine group with rational entries (only a finite algebra diagnostic).
def mul(g,h): return (g[0]*h[0],g[0]*h[1]+g[1])
def inv(g): return (1/g[0],-g[1]/g[0])
def val(): return (F(r.randint(1,9),r.randint(1,9)),F(r.randint(-9,9),r.randint(1,9)))
def transport(data,path):
    out=(F(1),F(0))
    for idx,forward in path: out=mul(out,data[idx] if forward else inv(data[idx]))
    return out
for _ in range(128):
    n=16
    raw=[val() for i in range(n)]; rep=[val() for i in range(n)]
    assigned=set(r.sample(range(n),5))
    p0=[(r.randrange(n),r.randrange(2)) for i in range(6)]
    p1=[(r.randrange(n),r.randrange(2)) for i in range(5)]
    e=r.randrange(n); links={x for x,d in p0+p1}|{e}
    u=[raw[i] if i in links else val() for i in range(n)]
    v=[rep[i] if i in links&assigned else val() for i in range(n)]
    def read(U,V,A):
        H=[V[i] if i in A else U[i] for i in range(n)]
        return (transport(U,p0),transport(U,p1),transport(H,p0),transport(H,p1),H[e])
    assert read(raw,rep,assigned)==read(u,v,assigned)
    assert read(raw,rep,set())==read(u,v,set())
    # joined + comparison paths must both be held for the capped radial difference.
    joined=p0+p1; comp=list(reversed(joined))
    assert transport(raw,joined)==transport(u,joined)
    assert transport(raw,comp)==transport(u,comp)
print("128 exact noncommutative directed path/held assigned raw closure diagnostics PASS")
