"""Independent R155 audit: finite fixtures, not a continuum proof.
Checks conditionals may be correlated and unequal marginal normalizers.
Also checks all 3D face stars modulo coloring and physical rooted gauge
independence of discrepancy witnesses via exact nonabelian Q8 holonomies."""
from fractions import Fraction as F
from itertools import product
from math import prod,sqrt
from random import Random
from pathlib import Path
import hashlib

def blob(path):
    data=path.read_bytes()
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
# Optional source root accepts flattened or project packet layout.
if __name__=="__main__":
    import sys
    if len(sys.argv)>1:
        src=Path(sys.argv[1])
        wanted={"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
                "cut_renyi150.md":"28028b6a780928c797a6d12adde025325443cc59",
                "replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601",
                "patch_exchange153.md":"8e71962031e089760c9cbe64275a8aa2807d431c",
                "center_quotient_covariant_transport.md":"cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9"}
        assert all(blob(src/k)==v for k,v in wanted.items())

# Q8 encoded (scalar sign +/-1, unit index 0,1,2,3).
def mul(a,b):
    s,i=a; t,j=b
    if not i:return s*t,j
    if not j:return s*t,i
    if i==j:return -s*t,0
    return s*t*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1),6-i-j
def inv(x):return x if x[1]==0 else (-x[0],x[1])
def angle(x): return 1 if x[1] else (0 if x[0]==1 else 2) # units pi/2
def pro(xs):
    ans=1,0
    for x in xs:ans=mul(ans,x)
    return ans
rng=Random(155)
group=list(product((1,-1),range(4)))
for _ in range(1800):
    a,b,h=[[rng.choice(group) for _ in range(4)] for i in range(3)]
    hb=[pro((h[i],b[i],inv(h[(i+1)%4]))) for i in range(4)]
    assert angle(pro(hb))==angle(pro(b))
    assert abs(angle(pro(a))-angle(pro(b)))<=sum(angle(mul(inv(i),j)) for i,j in zip(a,hb))

# COLOR TEST: canonical faces given by (lower corner, unsigned axes).
# On a single interior translate a list of parallel pivots contains only one
# physical edge per retained tangential edge; no two same-color stars overlap.
cache={}
for x3 in product(range(8), repeat=3):
    x=(-1,)+x3
    for axis in (1,2,3):
        key=axis,tuple(t%5 for t in x3)
        seen=cache.setdefault(key,set())
        for other in range(4):
            if other==axis:continue
            for side in (-1,1):
                lower=list(x)
                if side<0: lower[other]-=1
                face=(tuple(lower),tuple(sorted((axis,other))))
                assert face not in seen
                seen.add(face)

# A genuinely coupled six-spin Gibbs tilt. Base references at a fixed held
# complement are common across unknown pivots, not assumed actual product laws.
space=list(product((0,1),repeat=6))
refs=((F(9,10),F(1,10)),(F(2,10),F(8,10)))
def law(ref,sign):
    weight={x:prod(ref[k] for k in x)*(10000+sign*(2*sum(x)-5)**2
                           +sign*17*int(x[0]==x[-1])) for x in space}
    Z=sum(weight.values())
    return {x:v/Z for x,v in weight.items()},Z
def conditional(d,h):
    m=sum(v for x,v in d.items() if x[:len(h)]==h)
    return tuple(sum(v for x,v in d.items() if x[:len(h)]==h and x[len(h)]==i)/m for i in (0,1))
def affinity(p,q):return sum(sqrt(float(v*w)) for v,w in zip(p,q))
p,Zp=law(refs[0],1);q,Zq=law(refs[1],-1)
assert Zp!=Zq
bound=1.
for n in range(6):
    layer=0.
    for h in product((0,1),repeat=n):
        a,b=conditional(p,h),conditional(q,h)
        assert all(abs(c[0]-r[0])<F(1,100) for c,r in zip((a,b),refs))
        layer=max(layer,affinity(a,b))
    assert layer<0.72
    bound*=layer
actual=affinity(list(p.values()),list(q.values()))
assert actual<=bound+1e-12 and sum(min(p[x],q[x]) for x in space)<=actual
# Tilt actually couples edge 0 and 5, so no independent-product success by accident.
assert p[(0,0,0,0,0,0)]*p[(1,0,0,0,0,1)]!=p[(0,0,0,0,0,1)]*p[(1,0,0,0,0,0)]
print("PASS 1800 noncommutative class-angle registrations; 1536 pivot-star color overlaps excluded; exact rational joint laws with distinct normalizers and correlated pivots; conditional chain integrates within the product bound.")
