"""Independent exact quenched-sign review: no floating point or physics simulation."""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict, Counter
from hashlib import sha1
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PINS={
'center_quotient_covariant_transport.md':('d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
'soft_gate130.md':('r130_research','aae4e7d0b04257f692db6771832032c8b73293f4'),
'soft_quenched_sign131.md':('r131_research','d8318c68352abe9d29191385e0c1ec90f3766f4d')}
for name,(subdir,h) in PINS.items():
    p=ROOT/name
    if not p.exists(): p=ROOT.parent/subdir/name
    data=p.read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==h,name
c=Q(2,15); a=Q(143,100)
assert 1-a*a/2+a**4/24-a**6/720>c
sm=a/5
assert 5*sm*sm/2<1
k=Q(15,16)*(1-c+20*(sm*sm/2-sm**4/24))
assert k==Q(125928838399,80000000000)
assert 4*k-4==Q(45928838399,20000000000)>2
assert 48*c-4==Q(12,5)>2
# Use edge and face incidence on periodic torus; verify every row,
# including seam plaquettes, against explicit all-ones coboundary.
def shift(x,i,N):
    return tuple((v+(j==i))%N for j,v in enumerate(x))
def boundary(f,N):
    x,i,j=f
    return frozenset(((x,i),(shift(x,j,N),i),(x,j),(shift(x,i,N),j)))
def alpha(e):
    x,i=e
    return sum(x[:i])%2
total=0
for N in (6,8):
    fs=[(x,i,j) for x in product(range(N),repeat=4) for i,j in combinations(range(4),2)]
    bs={f:boundary(f,N) for f in fs}
    inc=defaultdict(set)
    for f,b in bs.items():
        assert len(b)==4 and sum(map(alpha,b))%2==1
        for e in b: inc[e].add(f)
    assert all(len(s)==6 for s in inc.values())
    for f,b in bs.items():
        adj=set().union(*(inc[e] for e in b))-{f}
        assert len(adj)==20
        assert all(len(bs[g]&b)==1 for g in adj)
    # Test all elementary cubes (dual closed six-face cycle),
    # including repeated shifts through periodic seams.
    for x in product(range(N),repeat=4):
        for axes in combinations(range(4),3):
            cube=[]
            for k in axes:
                i,j=(t for t in axes if t!=k)
                cube.extend(((x,i,j),(shift(x,k,N),i,j)))
            assert len(set(cube))==6
            counts=Counter(e for f in cube for e in bs[f])
            assert all(v%2==0 for v in counts.values())
    total+=len(fs)
# Independent finite fiber multiplicity and exact Gibbs/reference checks:
# Full 2x2 periodic square cochain (8 edges, 4 faces), arbitrary different
# rational site penalties. This fixture verifies the fiber normalization,
# not the four-dimensional min-size assertion.
N=2
fs=[(x,0,1) for x in product(range(N),repeat=2)]
edges=[(x,i) for x in product(range(N),repeat=2) for i in range(2)]
eidx={e:i for i,e in enumerate(edges)}
B=[[eidx[e] for e in boundary(f,N)] for f in fs]
mult=Counter(tuple(sum(z[i] for i in row)%2 for row in B) for z in product((0,1),repeat=len(edges)))
assert len(set(mult.values()))==1
pen=[Q(1,3),Q(2,5),Q(1,7),Q(3,8)]
weight=lambda b: __import__('math').prod(v for v,s in zip(pen,b) if s)
zero=(0,)*len(fs)
Z=sum(map(weight,mult)); kernel=mult[zero]
wts=[(tuple(sum(z[i] for i in row)%2 for row in B),z) for z in product((0,1),repeat=len(edges))]
TV=sum(abs(weight(b)/(Z*kernel)-(Q(1,kernel) if b==zero else 0)) for b,z in wts)/2
assert TV==1-1/Z
# Positive-fiber admissibility: odd syndromes cannot be removed, unlike the
# even exact syndromes; compare explicit reference density over only A.
for reference in product((0,1),repeat=4):
    admissible=any(b==reference for b in mult)
    assert admissible==(sum(reference)%2==0)
print(f'PASS {len(PINS)} pins; {total} periodic dual faces, degrees, parity and all elementary cubes; {len(wts)} full lift signs, TV and 16 reference syndromes; exact threshold, exponent')
