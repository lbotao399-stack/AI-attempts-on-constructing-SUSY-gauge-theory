"""Exact finite controls only. No cofinal Wilson interface probability is simulated."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod
from collections import defaultdict
r=Random(128031)
base=Path(__file__).resolve().parents[1]
pins={
'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
'r125_research/fsum125.md':'3574ea0e2fa377bf45cc2790413b03ce811d15f9',
'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
'r127_research/plane127.md':'62dc761402b6d7b874004777480525bfd0b6b64a',
'r127_research/plane_review127.md':'944df7764514afcded85cbda91b2f81d8e872f27',
'r127_research/plane_decay_crossreview127.md':'f57032ba041bbd2a24b4a165b3146b30c35f4cd2'}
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
for p,h in pins.items():read_pin(p,h)
G=range(4)
def chi(a):return (-1)**a.bit_count()
def bias(k):return F(sum(chi(i)*k[i] for i in G),sum(k))
def explicit(ks,hout):
    Z=S=0
    for hs in product(G,repeat=len(ks)):
        ds=[h^u for h,u in zip(hs,hs[1:]+(hout,))]
        w=prod(k[d] for k,d in zip(ks,ds)); Z+=w; S+=w*chi(hs[0])
    assert Z==prod(sum(k) for k in ks)
    assert F(S,Z)==chi(hout)*prod(map(bias,ks))
    return F(S,Z)
count=0
for j in range(1,6):
    for trial in range(5):
        ks=[[r.randint(1,97)**4 for _ in G] for _ in range(j)]
        for f in G:explicit(ks,f);count+=1
        for k in ks:
            pp=F(k[0]+k[3],sum(k)); pm=1-pp
            assert 1-bias(k)**2==4*pp*pm
            for h in G:assert bias([k[a^h] for a in G])==chi(h)*bias(k)
# A strongly correlated common shell environment, not independent actual losses.
k0=[1,1,1,1];k1=[10000,1,1,10000]
E=F(1,2)*(bias(k0)**4+bias(k1)**4)
assert E>(F(1,2)*(bias(k0)**2+bias(k1)**2))**2
# Four outcomes from actual independent conditional stacks on a mixture of environments.
mixture=[(7,[[3,1,2,13],[5,1,1,4]],[[1,4,8,1],[6,1,3,11]]),
         (3,[[2,1,1,8],[1,3,8,1]],[[3,4,1,2],[1,3,3,1]])]
S=X=Y=F(0)
for p,kx,ky in mixture:
    xx=explicit(kx,0); yy=explicit(ky,0); w=F(p,10)
    # Enumerate joint original orientation states, not their bias product formula.
    Z=M=0
    for a,b,c,d in product(G,repeat=4):
        v=kx[0][a^b]*kx[1][b]*ky[0][c^d]*ky[1][d];Z+=v;M+=v*chi(a)*chi(c)
    assert F(M,Z)==xx*yy
    S+=w*F(M,Z);X+=w*xx**2;Y+=w*yy**2
assert S*S<=X*Y
# True unit quaternions (SU(2)) and unoriented stored links on a finite 4D patch.
def mul(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
one=(1,0,0,0)
q8=[tuple((1 if j==i else 0)*s for j in range(4)) for i in G for s in (1,-1)]
palette=q8+[(F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0),(F(-7,25),0,0,F(24,25))]
def sh(v,i,n):return tuple(c+(n if j==i else 0) for j,c in enumerate(v))
def refl(v,h):return ((-v[0] if h&1 else v[0]),(1-v[1] if h&2 else v[1]),v[2],v[3])
def stored(v,w):return (v,w) if v<w else (w,v)
def inside(v):return -1<=v[0]<=1 and -1<=v[1]<=2 and 0<=v[2]<=1 and 0<=v[3]<=1
pts=list(product(range(-2,3),range(-2,4),range(-1,3),range(-1,3)))
P=set(pts);U={}
for v in pts:
    for i in G:
        w=sh(v,i,1)
        if w in P:U[v,w]=r.choice(palette)
def ev(v,w,h=0):
    inner=inside(v) and inside(w)
    a,b=(refl(v,h),refl(w,h)) if inner else (v,w)
    q=U[stored(a,b)]
    return q if a<b else inv(q)
plaq=[(v,sh(v,i,1),sh(sh(v,i,1),j,1),sh(v,j,1)) for v in pts for i,j in combinations(G,2)
      if sh(sh(v,i,1),j,1) in P]
nc=0;internal=[]
for h in G:
    E=I=0;D=defaultdict(lambda:[0,0,0,0])
    for p in plaq:
        edges=list(zip(p,p[1:]+p[:1]));ii=[n for n,(a,b) in enumerate(edges) if inside(a) and inside(b)]
        if not ii:continue
        q=one
        for a,b in edges:q=mul(q,ev(a,b,h))
        if len(ii)==4:I+=q[0];continue
        assert len(ii)==1
        n=ii[0];a,b=edges[n];z=one; nc+=1
        for c,d in edges[n+1:]+edges[:n]:z=mul(z,ev(c,d))
        # At reversed stored orientation use Re(U^-1 z)=Re(U z^-1).
        if b<a:z=inv(z)
        for k in G:D[stored(a,b)][k]+=z[k]
        E+=q[0]
    assert E==sum(mul(ev(*e,h),z)[0] for e,z in D.items())
    internal.append(I)
assert len(set(internal))==1
# Exact center character projection on a cyclic boundary, signed edge fields allowed;
# cosh(n log2), tanh(n log2) are rational. An artificial test is not a sampled μ.
edges=[(0,1),(1,2),(2,3),(3,0),(2,4),(4,5),(5,3)]
def even(mask):
    deg=[0]*6
    for k,(i,j) in enumerate(edges):
        if mask>>k&1:deg[i]^=1;deg[j]^=1
    return not any(deg)
masks=[m for m in range(1<<len(edges)) if even(m)]
assert len(masks)==4
for k in range(30):
    z=[r.choice((-3,-1,0,1,2,4)) for e in edges]
    lhs=sum(F(2)**sum(z[t]*s[i]*s[j] for t,(i,j) in enumerate(edges)) for s in product((-1,1),repeat=6))/64
    ez=[F(2)**n for n in z];cosh=[(q+1/q)/2 for q in ez]; tnh=[(q-1/q)/(q+1/q) for q in ez]
    rhs=prod(cosh)*sum(prod(t for j,t in enumerate(tnh) if m>>j&1) for m in masks)
    assert lhs==rhs
print(f'PASS {len(pins)} source blobs; {count} exact nested χ orbit enumerations incl nonfree relative reindexing algebra; correlated mixture and 2-stack norm; {nc} true SU(2) four-axis crossing checks and 4 mirror energy checks; 30 signed center-cycle expansions.')
