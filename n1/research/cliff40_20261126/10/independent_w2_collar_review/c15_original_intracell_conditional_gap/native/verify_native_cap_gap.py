from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter,defaultdict
P=list(product((-1,0,1),repeat=4))
def bond(u,v):return (min(u,v),max(u,v))
all_edges=set()
tree=set()
for p in P:
    for a in range(4):
        if p[a]<1:
            q=list(p);q[a]+=1;all_edges.add(bond(p,tuple(q)))
    if any(p):
        a=next(i for i in range(4) if p[i]);q=list(p);q[a]=0
        tree.add(bond(p,tuple(q)))
assert len(P)==81 and len(all_edges)==216 and len(tree)==80
non=all_edges-tree
assert len(non)*16==2176
h=defaultdict(F)
for target in P:
    routes=list(permutations([(i,v) for i,v in enumerate(target) if v]))
    hit=Counter()
    for route in routes:
        x=(0,0,0,0)
        for i,v in route:
            y=list(x);y[i]+=v;y=tuple(y)
            hit[bond(x,y)]+=1;x=y
        assert x==target
    for e,k in hit.items(): h[e]+=F(k,len(routes))**2
assert max(h[e] for e in non)==F(7,18)
q=F(139,1000)
assert F(4,81)*F(7,18)<q**2
g=F(4726,10000);eta=F(61,10000)
# acos(1-.003²/2)<.00305 by cosine upper Taylor, so actual diam<.0061.
rh=eta/2
assert 1-rh*rh/2+rh**4/24 < 1-F(3,1000)**2/2
d=2+2*q
nm=16+24*q
C=(1-d*eta/g)**-1
assert C<F(1031,1000)
mixed=24*(2*q+q*q)
HH=136*d*C*C*nm/(2*g*g)+135*d*nm/(2*g*g)+135*mixed/(2*g)+144
alpha=eta*eta*HH/4
assert alpha<F(268,1000)
assert 1/(1-alpha)<F(1365,1000)
assert F(1013,1000)/(1-alpha)<F(1383,1000)
print("136 physically varying intracell links per cell; exact max squared path hits=7/18")
print("original uniform conditioned Wasserstein alpha %.12g < .268"%float(alpha))
print("original cap Poincare constants coarse unmeasured %.12g, measured root-invariant %.12g"%(float(1/(1-alpha)), float(F(1013,1000)/(1-alpha))))

