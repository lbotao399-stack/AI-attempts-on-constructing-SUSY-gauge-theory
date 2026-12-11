"""D06 R139: immutable input receipts and exact finite center-character checks."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product, combinations
from pathlib import Path
from os import environ

here = Path(__file__).resolve().parent
bases = ([Path(environ["D06_SOURCE_ROOT"])] if "D06_SOURCE_ROOT" in environ
         else [here.parent/"r138_leads"/"replay_repo"]+[p for p in here.parents if p.name=="n1"])
pins = {
"covariant_translation_stress_dec09.md":"c0622959cf28b586e86b71bf18abdea4ca146998",
"all_slab_majorana_transfer.md":"e43f6139774cd87ca54f764fa8f9705667c8726c",
"source_transfer_theorem.md":"75324f1cb1179284b54652d2eb2dc8f16e2087a5",
"electric_fsum_lead113.md":"1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b",
"electric_candidate115.md":"7fdc2384262321fa4505acdc919eee24a08baf0c",
"physical_tangent135.md":"5ce06f93e14920da28523e5bf823a72d3ac6d4fa",
"singlet138.md":"6d3cf21eeef72a772bed94a2976e079038d2b672",
"haar_force138.md":"021c5a80a4d02a007c302116d1c222a4220056b2",
"ward_leakage138.md":"50ef85b2474b28eb04dc512af7a6663869a680e5"}
def gitblob(p):
    x=p.read_bytes()
    return sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
for name,ref in pins.items():
    assert any(gitblob(p)==ref for b in bases if b.is_dir() for p in b.rglob(name)),(name,ref)

N=4
sites=list(product(range(N),repeat=3))
def step(x,i,v):
    return tuple((x[k]+v*(k==i))%N for k in range(3))
def face(x,i,j):
    return frozenset([(x,i),(step(x,i,1),j),(step(x,j,1),i),(x,j)])
faces={face(x,i,j) for x in sites for i,j in combinations(range(3),2)}
edges={(x,i) for x in sites for i in range(3)}
stars={e:[p for p in faces if e in p] for e in edges}
masks=set()
for st in stars.values():
    assert len(st)==4
    for k in range(5):
        for fs in combinations(st,k):
            X=frozenset()
            for p in fs:X=X^p
            assert len(X)==3*k+(k%2) and len(X)!=8
            masks.add(X)
targets=set()
for x in sites:
    for i,j in combinations(range(3),2):
        u=step(x,i,-1); v=step(x,j,-1)
        st=[face(z,i,j) for z in (x,u,step(u,j,-1),v)]
        for s,t in ((0,2),(1,3)):
            X=st[s]^st[t]
            assert len(X)==8 and X not in masks and X not in targets
            targets.add(X)
assert len(targets)==6*N**3
# Rational unit plaquette quaternions; each clover plaquette has private
# external links, so all four holonomies can be chosen independently.
q=[(F(0),F(1),F(0),F(0)),(F(3,5),F(0),F(4,5),F(0)),
   (F(0),F(2,3),F(2,3),F(1,3)),(F(5,13),F(12,13),F(0),F(0))]
assert all(sum(v*v for v in u)==1 for u in q)
beta=F(7,3); total=0
for signs in product((-1,1),repeat=4):
    F2=sum((sum(signs[n]*q[n][a] for n in range(4))/2)**2 for a in (1,2,3))
    spatial=F(3,16)*sum(signs[n]*q[n][0] for n in range(4))
    total+=signs[0]*signs[2]*(spatial-beta*F2/8)/16
assert total==-beta/16*sum(q[0][a]*q[2][a] for a in (1,2,3))
print(f"OK {len(pins)} genuine source blobs; {len(stars)} edge stars, {len(targets)} opposite pairs, rational coefficient {total}.")
