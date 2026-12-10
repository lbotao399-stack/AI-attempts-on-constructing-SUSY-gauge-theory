"""Independent exact review: conditional shell orbits and relative-frame integration.
Finite Q8 fixtures are checks of group/likelihood algebra, NOT SU(2) cutoff estimates.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random
from math import prod

p=Path(__file__).resolve().parent
pins={
'r128_research/plane128.md':'fcf3c84a508c96f9222c3cf14a7699e473427d5f',
'r128_research/Plane128.lean':'214a4d533afb52d30224e83356d5852061f1409a',
'r128_research/verify_plane128.py':'9b3f0038db6ae7d3b5df15789b0ba2a7486a7957',
'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
'r117_research/compatible_mixed117.md':'9aff0a1897561658168b71f0e4b404e18952a2f1',
'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08',
'r125_research/fsum125.md':'3574ea0e2fa377bf45cc2790413b03ce811d15f9',
'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
'r127_research/plane127.md':'62dc761402b6d7b874004777480525bfd0b6b64a'}
for f,h in pins.items():
    z=p/Path(f).name
    if not z.exists():z=p.parent/f
    b=z.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Exact 4D rectangular edge-box shell tests (nonperiodic private chart).
# The interval radius is in a scaling-sized finite fixture so exhaustive
# boundary checks are practical. Proof in review justifies arbitrary sizes.
R=range(4); walls=(2,5,8)
def lev(v):
    return max(abs(2*v[0]),abs(2*v[1]-1),abs(2*v[2]),abs(2*v[3]))
def label(a,b):
    d=max(lev(a),lev(b))
    return sum(2*w<d for w in walls)
def mirror(v,h):
    return ((-v[0] if h&1 else v[0]),(1-v[1] if h&2 else v[1]),v[2],v[3])
def adj(v,i,z):
    return tuple(x+(z if j==i else 0) for j,x in enumerate(v))
switch=[set() for _ in walls]
count=0
for v in product(range(-9,10),repeat=4):
    l=set(label(v,adj(v,j,z)) for j,z in product(R,(-1,1)))
    assert max(l)-min(l)<=1
    if len(l)==2:switch[min(l)].add(v)
    for i in R:
        w=adj(v,i,1);a=label(v,w)
        for h in R:
            assert label(mirror(v,h),mirror(w,h))==a
        count+=1
assert all(switch[i] and all(not switch[i]&switch[j] for j in range(i)) for i in range(3))
for i,S in enumerate(switch):
    for v in S:
        assert 2*walls[i]-1<=lev(v)<=2*walls[i]
# A complete read contained in an L-infty radius-one vertex box
# cannot touch three shells. Extreme corner labels bound *all* edge reads.
for v in product(range(-10,11),repeat=4):
    lo=max(max(abs(2*v[0])-2,0),max(abs(2*v[1]-1)-2,1),max(abs(2*v[2])-2,0),max(abs(2*v[3])-2,0))
    hi=lev(v)+2
    assert sum(2*w<hi for w in walls)-sum(2*w<lo for w in walls)<=1

# True nonfree action: enumerate distinct orbit elements versus redundant
# group coordinates. G acts by swapping two mirror bits in a four-vector.
G=range(4)
chi=lambda h:(-1)**h.bit_count()
def act(A,h):return tuple(A[g^h] for g in G)
source=lambda A:sum(chi(g)*A[g] for g in G)
def like(A,B):return Q(2)**sum(a*b for a,b in zip(A,B))
for X,Y,Z in [
  ((1,0,0,1),(2,2,1,1),(0,0,0,0)),
  ((1,1,0,0),(1,2,0,1),(0,2,1,0)),
  ((3,1,0,3),(0,1,1,2),(1,0,2,1))]:
    # Weighted conditioning on fixed individual unweighted orbits. X,Y
    # may be stabilized by a nontrivial mirror subgroup; no free-action claim.
    Ox=set(act(X,h) for h in G); Oy=set(act(Y,h) for h in G)
    def expectation(A,B):
        z=sum(like(a,b)*like(b,Z) for a,b in product(A,B))
        s=sum(like(a,b)*like(b,Z)*source(a) for a,b in product(A,B))
        return s/z
    k1=[like(act(X,h),Y) for h in G];k2=[like(act(Y,h),Z) for h in G]
    bias=lambda K:sum(chi(h)*K[h] for h in G)/sum(K)
    assert expectation(Ox,Oy)==expectation([act(X,h) for h in G],[act(Y,h) for h in G])
    assert expectation(Ox,Oy)==source(X)*bias(k1)*bias(k2)

# Q8 subgroup of actual unit quaternions. An interface block has two
# endpoint vertices and two paths between them, on each side. Products
# of inner paths with opposite outer staples are closed SU(2) words.
# Internal degree-two frame variables of each path cancel. The four
# disjoint copies of that block are permuted by the two involutions;
# an annulus has distinct inner and outer endpoints.
units=(1,2,3,4,-1,-2,-3,-4)
def qmul(a,b):
    s=(1 if a>0 else -1)*(1 if b>0 else -1);a,b=abs(a),abs(b)
    if a==1:return s*b
    if b==1:return s*a
    if a==b:return -s
    tab={(2,3):4,(3,4):2,(4,2):3,(3,2):-4,(4,3):-2,(2,4):-3}
    return s*tab[a,b]
def qi(a):return a if abs(a)==1 else -a
def qword(*a):
    u=1
    for v in a:u=qmul(u,v)
    return u
def halftrace(a):return a if abs(a)==1 else 0
def adjtrace(a):return 3 if abs(a)==1 else -1
def rel_transform(A,l,r):return tuple(qword(l,a,qi(r)) for a in A)
def weight(A,B):
    # A closed-word fundamental Boltzmann factor together with a different
    # adjoint closed trace. This includes relative frame dependence beyond
    # an abelian spin comparator; no claim of actual R78 coefficient choice.
    cycles=[qword(a,qi(b)) for a,b in zip(A,B)]
    exponent=2*sum(map(halftrace,cycles))+(adjtrace(qword(cycles[0],cycles[1]))+1)//4
    return Q(2)**exponent
def hframe(A,B):
    return sum(weight(rel_transform(A,l,r),B) for l,r in product(units,repeat=2))/64

# Check common-frame invariance and exact reduction; the endpoint gauge
# transformations on both sides produce relative independent uniform frames.
A=(2,3); B=(-4,1)
rel=Counter(qmul(qi(g),h) for g,h in product(units,repeat=2))
assert set(rel.values())=={8}
direct=sum(weight(rel_transform(A,l,r),rel_transform(B,a,b)) for l,r,a,b in product(units,repeat=4))/4096
assert direct==hframe(A,B)

rng=Random(83531); nonzero=0
for rep in range(6):
    # Loop class labels chosen with nonzero mixed source; each path's
    # separate gauge frame is integrated, so only actual relative data remain.
    X=tuple((rng.choice(units),rng.choice(units)) for _ in G)
    Y=tuple((rng.choice(units),rng.choice(units)) for _ in G)
    Z=tuple((rng.choice(units),rng.choice(units)) for _ in G)
    W=tuple((rng.choice(units),rng.choice(units)) for _ in G)
    # Distinct Y and Z stand for inner vs outer interfaces of one annulus.
    vals1={(i,j):hframe(X[i],Y[j]) for i,j in product(G,repeat=2)}
    vals2={(i,j):hframe(Z[i],W[j]) for i,j in product(G,repeat=2)}
    k1=[prod(vals1[i^h,i] for i in G) for h in G]
    k2=[prod(vals2[i^h,i] for i in G) for h in G]
    num=den=Q(0)
    for h,u in product(G,repeat=2):
        # This explicitly computes joint weights by summing each independent
        # frame family with BOTH absolute orientations held, without first
        # replacing by relative mirror angles.
        wt=prod(vals1[i^h,i^u]*vals2[i^u,i] for i in G)
        assert wt==k1[h^u]*k2[u]
        den+=wt;num+=wt*chi(h)
    assert num/den==bias(k1)*bias(k2)
    if bias(k1)*bias(k2):nonzero+=1
assert nonzero>0

# Finite L² contraction for coarse gauge+mirror orbit vs refining by
# a correlated finite frame label on the same orbit; no assertion of
# pointwise monotonicity of the per-interface biases.
N=Q(0); E=Q(0); total=Q(0)
fine=[]
for l in range(3):
    a=[Q((h+1)*(l+1)+((h^l)**2+1)) for h in G]
    b=[Q((4-h)*(l+1)+((h+l)**2+1)) for h in G]
    z=prod((sum(a),sum(b)))
    x=bias(a)*bias(b)
    fine.append((z,x))
    total+=z;N+=z*x;E+=z*x*x
assert N*N/total<=E

print(f'PASS {len(pins)} frozen pins, {count} stored-link reflected labels over exhaustive 4D edge-box geometry and 3 disjoint switch sets; nonfree orbit multiplicity checks; exact two-frame Q8 quotient and {nonzero}/6 nonzero mixed-character nested frame cases; refined-to-coarse L2 contraction.')
