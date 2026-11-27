from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import factorial
import hashlib,json,numpy as np,sys
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
xyz,fw,bw=geometry(6)
def leaves(x):
    out=set()
    for i,j in combinations((1,2,3),2):
        path=[(i,1),(j,1),(i,-1),(j,-1)]
        for k in range(4):
            s=x; L=set()
            for axis,sign in path[k:]+path[:k]:
                if sign<0:s=int(bw[s,axis])
                L.add((s,axis))
                if sign>0:s=int(fw[s,axis])
            assert s==x
            out.add(frozenset(L))
    return out
S={x:leaves(x) for x in range(216)}
P=next(iter(S[0]));hits=0
for x in S:
    for j in range(1,4):
        for y in (int(fw[x,j]),int(bw[x,j])):
            common=S[x]&S[y]
            assert len(common)==4
            hits+=P in common
            assert all(len(L^M)>=6 for L in S[x] for M in S[y] if L!=M)
assert hits==8
U=np.zeros((6**4,4,4)); U[:,:,0]=1
U[0,1,0]=-1
# Only time0 spatial action through the one negative link, counted independently.
# Full curvature returns total including time plaquettes as well; check all native touched total.
_,total=curvature(U,(xyz,fw,bw)); assert total==12
spatial=0
for i,j in combinations((1,2,3),2):
    z=xyz[:,0]==0
    signs=U[:,i,0]*U[fw[:,i],j,0]*U[fw[:,j],i,0]*U[:,j,0]
    spatial+=np.count_nonzero(signs[z]<0)
assert spatial==4
def b(m):
    t=F(4**m,factorial(m)); h=t
    for k in range(1,65):t*=F(16,k*(m+k));h+=t
    r=F(16,65*(65+m));return h,h+t*r/(1-r)
low,high=b(1)
def q(i):
    l,h=b(i+1)
    return l/high,h/low
n=F(216*6*4*3,16); delta=F(hits*3,16); assert n==972 and delta==F(3,2)
a1,b1=q(1);a2,b2=q(2)
def dec(l,h):
    k=10**21
    lo=(l*k).numerator//(l*k).denominator
    hi=-((-h*k).numerator//(-h*k).denominator)
    return [f'{lo//k}.{lo%k:021d}', f'{hi//k}.{hi%k:021d}']
print(json.dumps(dict(status='PASS',native_directed_nearest_pairs=216*6,common_leaves_per_pair=4,selected_P_pair_hits=hits,
  normalized_hop_moment=dec(n*a1**12,n*b1**12),first_partial_derivative=dec(F(3,2)*n*a1**12,F(3,2)*n*b1**12),
  single_Wilson_plaquette_hop_moment=dec((n-delta*b2)*a1**12,(n-delta*a2)*b1**12),
  actual_spatial_weight_single_center_flip='exp(-64)',scope='gauge-projected first fermion correction; no full beta8 margin'),indent=2))
