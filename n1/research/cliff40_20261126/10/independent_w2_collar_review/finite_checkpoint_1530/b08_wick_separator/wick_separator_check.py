from fractions import Fraction as F
from math import comb,factorial
from itertools import product,combinations
from collections import Counter,defaultdict
import json
def mu(k):return F(comb(2*k,k),(k+1)*4**k)
def even_cofactor(k):
    # E[q0^(2k)*R00²], exact S³ moment.
    return F(7,15)*mu(k)-F(8,5)*mu(k+1)+F(32,15)*mu(k+2)
assert even_cofactor(0)==F(1,3)
N=300
D=sum((F(48**j,factorial(j)) for j in range(N+1)),F(0))
T=F(48**(N+1),factorial(N+1))/(1-F(48,N+2))
A=sum((F(48**(2*k),factorial(2*k))*even_cofactor(k) for k in range(N//2+1)),F(0))
lo=-F(A+T,D); hi=-F(A,D+T)
assert F(-1)<lo<hi<F(0) and hi-lo<F(1,10**90)
# Hypergraph primal edges for original nearest neighbor Wilson fermion
# bonds and pure Wilson plaquettes; one vertex per full-site mask or link.
L=6; pts=list(product(range(L),repeat=4))
def step(x,a):
    y=list(x);y[a]=(y[a]+1)%L;return tuple(y)
adj=defaultdict(set)
def factor(*vs):
    for a,b in combinations(vs,2):
        adj[a].add(b);adj[b].add(a)
for x in pts:
    for a in range(4):
        factor((x,a),(x,4),(step(x,a),4))
    for a,b in combinations(range(4),2):
        factor((x,a),(step(x,a),b),(step(x,b),a),(x,b))
written=set(); front=set(); peak={'total':(0,0,0),'links':(0,0,0),'sites':(0,0,0)}
slabs=[]
for x in pts:
    for a in range(5):
        v=(x,a);written.add(v);front.discard(v)
        front.update(adj[v]-written)
        l=sum(i!=4 for _,i in front);g=len(front)-l
        for key,k in [('total',l+g),('links',l),('sites',g)]:
            if k>peak[key][0]:peak[key]=(k,l,g)
    if x[1:]==(5,5,5):slabs.append([x[0],l,g])
assert len(written)==6480
print(json.dumps(dict(scope='one-link exact original local Wick tensor coefficient, not native integrated vacuum or mark',
    conditioned_cofactor_lo_rounded=float(lo),conditioned_cofactor_hi_rounded=float(hi),
    enclosure_width_upper='10^-90',original_vacuum_primal_vertices=len(written),
    path_order_peak_type_counts=peak,path_order_width_upper=peak['total'][0],post_slab_link_site_counts=slabs),indent=2))
