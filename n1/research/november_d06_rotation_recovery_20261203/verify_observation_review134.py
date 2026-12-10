"""Independent exact R134 review: finite quaternion orbit contractions and Mayer
tree cancellation, not a formal proof of analytic entropy estimates."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from hashlib import sha1

here = Path(__file__).resolve().parent
pins = {
    "center_quotient_covariant_transport.md": ("d06_r84", "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9"),
    "actual_noise_localization.md": ("d06_r85", "5bfded6d3b6d93a0eddba199b4398323e53ac015"),
    "sparse_orbit_localization.md": ("d06_r86", "b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a"),
    "actual_scalar_source_entropy.md": ("d06_r87", "ef917c7b875f30f4472b435d31505faea48424c1"),
    "lift_score129.md": ("r129_research", "ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671"),
}
def blob(p):
    b=p.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
for name,(folder,sha) in pins.items():
    assert any(p.is_file() and blob(p)==sha for p in
               (here/name,here.parent/folder/name)),name

def quat(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
basis = [tuple(int(i==j) for i in range(4)) for j in range(4)]
I=basis[0]
# Gauge labels on a 4-cycle. Given linear edge factors, each gauge vertex
# is read twice; positive coordinate-basis cubature computes its exact
# Haar second moment. Directed inversions of edges/insertion labels agree.
ns = [tuple(map(F,n)) for n in
      ((1,0,0,0),(0,1,0,0),(F(3,5),F(4,5),0,0),
       (F(1,2),F(-1,2),F(1,2),F(1,2)))]
cases=0
def cycle_gram(chord, vecs, reversed_flags, length=4):
    total=0
    for gs in product(basis,repeat=length):
        w=1
        for i in range(length):
            u=quat(quat(gs[i],chord if i==length-1 else I),inv(gs[(i+1)%length]))
            n=vecs[i]
            if reversed_flags[i]:
                u,n=inv(u),inv(n)
            w*=dot(n,u)
        total+=w
    return F(total,4**length)
from functools import reduce
for vecs in ((I,)*4,tuple(ns),tuple(reversed(ns)),
             (ns[3],ns[1],ns[2],ns[2])):
    nprod=reduce(quat,vecs,I)[0]
    for chord in (I,*basis[1:],(F(3,5),0,F(4,5),0),
                 (F(3,5),F(4,5),0,0),(-1,0,0,0)):
        for rev in ((False,)*4,(True,False,True,False)):
            assert cycle_gram(chord,vecs,rev)==F(1,64)*chord[0]*nprod
            # In particular imaginary tangent components vanish exactly.
            cases+=1

# A figure eight (two square polymers sharing one gauge vertex) exercises
# quartic Haar moments at that vertex and the global conjugation symmetry
# where there are two chords rather than one. Positive quadrature:
# 1/3 uniform coordinate basis (even total degree), 2/3 hypercube corners.
cubature=[(g,F(1,12)) for g in basis]
cubature += [(tuple(F(s,2) for s in signs),F(1,24))
             for signs in product((-1,1),repeat=4)]
assert sum(w for _,w in cubature)==1
for a,b,c,d in product(range(4),repeat=4):
    lhs=sum(w*g[a]*g[b]*g[c]*g[d] for g,w in cubature)
    rhs=F(int(a==b and c==d)+int(a==c and b==d)+int(a==d and b==c),24)
    assert lhs==rhs

def rooted_cycle(chord,vecs,groot):
    total=0
    for gs in product(basis,repeat=3):
        gauges=(groot,*gs)
        w=1
        for i in range(4):
            u=quat(quat(gauges[i],chord if i==3 else I),inv(gauges[(i+1)%4]))
            w*=dot(vecs[i],u)
        total+=w
    return F(total,4**3)
# Differentiation of the second-order local hidden-holonomy dependence at
# identity: each imaginary tangent substituted in one chord leaves zero
# after the shared root is integrated, even when clover-like loops touch.
figures=0
vecs=(I,I,I,I)
# Exercise arbitrary output axes with nontrivial product at the shared root.
for v in ((I,I,I,I),tuple(ns)):
    l=[{g: rooted_cycle(q,v,g) for g,_ in cubature} for q in basis]
    r=[{g: rooted_cycle(q,vecs,g) for g,_ in cubature} for q in basis]
    for i in range(1,4):
        assert sum(w*l[0][g]*r[i][g] for g,w in cubature)==0
        assert sum(w*l[i][g]*r[0][g] for g,w in cubature)==0
        figures+=2

# Mayer alternating sum vs independently computed Kruskal tree intervals,
# exhaustive allowed incompatibility graphs on up to five labeled vertices.
def min_tree(n,edges,mask):
    parent=list(range(n))
    def find(i):
        while parent[i]!=i: i=parent[i]
        return i
    tree=0
    for j,(a,b) in enumerate(edges):
        if mask>>j & 1:
            aa,bb=find(a),find(b)
            if aa!=bb:
                parent[aa]=bb;tree|=1<<j
    return tree if tree.bit_count()==n-1 else None
mayer=0; connected_subgraphs=0
for n in range(2,6):
    edges=list(combinations(range(n),2)); ne=len(edges)
    tree_of=[min_tree(n,edges,mask) for mask in range(1<<ne)]
    for allowed in range(1<<ne):
        groups={}
        sub=allowed
        while True:
            tr=tree_of[sub]
            if tr is not None:
                groups.setdefault(tr,[]).append(sub)
                connected_subgraphs+=1
            if sub==0: break
            sub=(sub-1)&allowed
        phi=sum((-1)**x.bit_count() for xs in groups.values() for x in xs)
        # Actual Kruskal intervals: each group contains all subsets between
        # its unique minimum tree and maximum permitted mask.
        for tr,xs in groups.items():
            assert tr in xs
            maximum=0
            for x in xs: maximum |= x
            assert len(xs)==2**((maximum^tr).bit_count())
            assert all((x&tr)==tr and x&maximum==x for x in xs)
            assert sum((-1)**x.bit_count() for x in xs) in (0,(-1)**(n-1))
        assert abs(phi)<=len(groups)
        mayer+=1
print(f"R134 independent replay PASS: {len(pins)} authentic source pins, "
      f"{cases} finite quaternion square fixtures, 256 exact Haar fourth moments, "
      f"{figures} shared-vertex first-jet cancellations, {mayer} Mayer allowed graphs, "
      f"{connected_subgraphs} connected-subgraph tree interval instances.")
