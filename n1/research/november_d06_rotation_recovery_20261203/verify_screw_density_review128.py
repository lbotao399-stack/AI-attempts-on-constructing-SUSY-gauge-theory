"""Exact finite controls; no thermal probability estimated by simulation."""
from pathlib import Path
from hashlib import sha1
from itertools import product, combinations
from random import Random
from fractions import Fraction as F
from math import prod
base=Path(__file__).resolve().parents[1]
pins={'screw128.md':'fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c',
      'screw_density128.md':'cfd2e8ce1e784267a3c4863f756fe414720a9cb5'}
# Reproduce source pins both in the flat committed packet and the round workspace.
def read_pin(rel, digest):
    here=Path(__file__).resolve().parent
    pinned={
      '75324f1cb1179284b54652d2eb2dc8f16e2087a5':'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md',
      'e43f6139774cd87ca54f764fa8f9705667c8726c':'n1/research/continuum_20261124/all_slab_majorana_transfer.md',
      'f2f17d338387bba7ef075c905fcffe116fae9151':'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md',
      'be98d82487246de323997d672db2f502a037ea08':'source_pin_all_ap_reflection_be98.md'}
    paths=[here/Path(rel).name,here.parent/rel]
    if digest in pinned:
        path=pinned[digest]
        paths += [here/Path(path).name]+[root/path for root in here.parents]
    for p in paths:
        if not p.is_file():continue
        raw=p.read_bytes()
        # Connector SHA-named historical caches may contain one added newline.
        options=[raw]+([raw[:-1]] if p.name==digest+'.md' and raw.endswith(b'\n') else [])
        for b in options:
            if sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==digest:return b
    raise AssertionError(f'missing or mismatched pinned source: {rel} @ {digest}')
for p,h in pins.items():read_pin('r128_research/'+p,h)
# In each orientation, construct tree chart from perpendicular layer paths.
for N in (4,6,8):
    pts=list(product(range(N),repeat=3))
    for i in range(3):
        j,k=[a for a in range(3) if a!=i]
        # Every perpendicular lattice layer: tree goes first along j, then
        # along k only at j=0. Between layers add i-line at (j,k)=(0,0).
        E=[]
        for v in pts:
            for a in (i,j,k):
                if v[a]==N-1:continue
                if a==i and (v[j]!=0 or v[k]!=0):continue
                if a==k and v[j]!=0:continue
                w=tuple(t+(c==a) for c,t in enumerate(v));E.append((v,a,w))
        assert len(E)==N**3-1
        assert sum(a==i for v,a,w in E)==N-1
        sets={v:{v} for v in pts}
        for v,a,w in E:
            assert sets[v] is not sets[w]
            s=sets[v]|sets[w]
            for u in s:sets[u]=s
        assert len(sets[pts[0]])==N**3
# Actual SU2 quaternion subgroup central convolution, equivariance under all endpoint
# Haar rotations in finite subgroup, not an approximation to the Gibbs model.
def m(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
S=[tuple((1 if j==i else 0)*s for j in range(4)) for i in range(4) for s in (1,-1)]
r=Random(12823);f={g:r.randrange(-10,11) for g in S}
def K(g):return (2**(1+g[0]))
def conv(f,g):return sum(K(m(inv(g),h))*f[h] for h in S)
for a,b in product(S,repeat=2):
    fv={g:f[m(m(a,g),inv(b))] for g in S}
    for g in S:assert conv(fv,g)==conv(f,m(m(a,g),inv(b)))
# Count bound sum(n+1)^2 <= (1+b)^3 at every integer cutoff
for b in range(150):assert sum((n+1)**2 for n in range(b+1)) <= (1+b)**3
# Noncommuting amplitude localization. U=diag(1,-1,-1,1);
# X positive, U-commuting, P an electric rank-two projection commutes with U
# but need not commute with X. Using N even avoids matrix square roots.
def matmul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def T(A):return [list(x) for x in zip(*A)]
def diag(v):return [[F(a if i==j else 0) for j in range(len(v))] for i,a in enumerate(v)]
def power(A,n):
    R=diag([1]*len(A))
    for _ in range(n):R=matmul(R,A)
    return R
def norm2(A):return sum(x*x for row in A for x in row)
U=diag([1,-1,-1,1]);I=diag([1]*4)
Z=[[I[i][j]-U[i][j] for j in range(4)] for i in range(4)]
count=0
for k in range(20):
    X=diag([r.randint(5,20) for j in range(4)])
    X[0][3]=X[3][0]=F(r.randrange(1,2))
    X[1][2]=X[2][1]=F(r.randrange(1,3))
    # Split P into two independent rank-one projectors on U sign sectors.
    P=[[F(0) for _ in range(4)] for j in range(4)]
    for (a,b) in [(0,3),(1,2)]:
        x,y=r.choice([(F(3,5),F(4,5)),(F(5,13),F(-12,13))])
        P[a][a]=x*x;P[b][b]=y*y;P[a][b]=P[b][a]=x*y
    assert matmul(U,P)==matmul(P,U) and matmul(P,P)==P
    assert matmul(P,X)!=matmul(X,P)
    n=2*r.randint(1,4);Y=power(X,n);Q=[[I[i][j]-P[i][j] for j in range(4)] for i in range(4)]
    for d in range(1,6):
        actual=tr(matmul(power(Z,d),Y))
        retained=F(1,2**d)*norm2(matmul(P,matmul(power(Z,d),power(X,n//2))))
        removed=actual-retained
        assert removed==tr(matmul(Q,matmul(power(Z,d),Y)))
        assert 0<=removed<=2**d*tr(matmul(Q,Y))
        count+=1
print(f'PASS two frozen candidate blobs; 9 exact orientation-specific tree charts; 512 finite SU2 subgroup endpoint equivariance checks; 150 diagonal dimension checks; {count} noncommuting amplitude localization checks.')
