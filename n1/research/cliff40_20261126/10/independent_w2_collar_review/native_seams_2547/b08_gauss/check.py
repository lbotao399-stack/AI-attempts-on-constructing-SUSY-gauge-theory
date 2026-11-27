import json
from math import log10,factorial
from fractions import Fraction as F
N=36
def step(x,a):
    y=list(x); y[a]=(y[a]+1)%N
    return tuple(y)
def eff(edges,a):
    return sum(b==a and x[b]==N-1 for x,b in edges)%2
tiles=[]
for z in range(N):
    for x in range(0,N,2):
        for y in range(0,N,2):
            o=(x,y,z)
            tiles.append(frozenset(((o,0),(step(o,0),1),(step(o,1),0),(o,1))))
all_e=set()
for t in tiles:
    assert not all_e&t and all(eff(t,a)==0 for a in range(3))
    all_e.update(t)
loops=[]
for a in range(3):
    arr=[]
    for i in range(N):
        x=[0]*3; x[a]=i
        arr.append((tuple(x),a))
    e=frozenset(arr)
    assert tuple(eff(e,b) for b in range(3))==tuple(int(a==b) for b in range(3))
    loops.append(e)
W=set().union(*loops)
assert len(W)==3*N
free=sum(not t&W for t in tiles)
assert len(tiles)==11664 and free>=11592
def bess(n,kmax=48):
    a=[F(4**(2*k+n),factorial(k)*factorial(k+n)) for k in range(kmax+1)]
    r=F(16,(kmax+1)*(kmax+n+1))
    return sum(a),sum(a)+a[-1]*r/(1-r)
a,b=bess(2); c,d=bess(1)
lo,hi=a/d,b/c
assert 0 < lo < hi < 1
assert hi-lo < F(1,10**48)
print(json.dumps(dict(L=69,N=N,neutral=len(tiles),all_sectors=free,
 gauge_orthogonal_log10_bound_neutral=len(tiles)*log10(70),
 gauge_orthogonal_log10_bound_any=free*log10(70),
 pure_K_I2_over_I1=[float(lo),float(hi)], pure_K_contractible_l1_display=float(lo**4),
 pure_K_winding_l1_display=float(lo**36),
 normalized_non_negligible=False),indent=2))
