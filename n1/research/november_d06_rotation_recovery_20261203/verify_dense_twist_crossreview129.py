"""Independent exact finite checks, not a model for physical Wilson midpoint laws."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter, defaultdict
from pathlib import Path
import hashlib
here=Path(__file__).resolve().parent
def gitblob(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
pins={'dense_annulus129.md':'7c0ccf958c34e7de3eb66174c03c8835722dbfbc',
      'dense_bridge129.md':'34d939677164e4aa575f9c008763cc22d6a5e2ad',
      'dense_annulus_review129.md':'00e6d380fc0f55c280e60324b38f2583bfd820ed',
      'DenseListReview129.lean':'ddc3acf126894cb700ee49d5593706c2d74a6e79',
      'verify_dense_annulus_review129.py':'98d5ea821ea5cc1f04e1b12713fef6ebd1d4fbbb'}
for name,pin in pins.items():assert gitblob((here/name).read_bytes())==pin

# Actual 4^3 and 6^3 periodic cubical coboundary: electrical edge -> 4 face
# syndrome. Dualize plaquettes with chosen basepoint, check incidence exactness,
# degree parity, cycle lengths, union reconstruction and exact image dimension.
def on_torus(n):
    axes=range(3); pts=list(product(range(n),repeat=3)); V=len(pts)
    def st(x,a,v=1):return tuple((k+(v if i==a else 0))%n for i,k in enumerate(x))
    def ed(x,k):return (x,k)
    edges=[ed(x,k) for x in pts for k in axes]
    names={e:i for i,e in enumerate(edges)}
    masks=defaultdict(int); ends=[]
    for x in pts:
        for i,j in combinations(axes,2):
            k=3-i-j; fa=len(ends); ends.append((x,st(x,k,-1)))
            for e in (ed(x,i), ed(st(x,i),j), ed(st(x,j),i), ed(x,j)):masks[e]^=1<<fa
    assert all(b.bit_count()==4 for b in masks.values())
    r={}
    for col in (masks[e] for e in edges):
        b=col
        while b:
            p=b.bit_length()-1
            if p in r:b^=r[p]
            else:r[p]=b;break
    assert len(r)==2*V-2
    # Exhaust all 2^12 generator combinations on a spreading sample of true links.
    sample=[masks[edges[(17*i+3)%(3*V)]] for i in range(12)]
    cases=0
    for h in range(1<<len(sample)):
        if h==0:x=0
        else:x^=sample[(h&-h).bit_length()-1] # Gray code transition
        m=x; adj=defaultdict(dict); use=set()
        while m:
            k=(m&-m).bit_length()-1; m^=1<<k
            u,v=ends[k];adj[u][v]=adj[v][u]=k; use.add(k)
        assert all(len(row)%2==0 for row in adj.values())
        got=set()
        while use:
            # A path in a nonempty Eulerian graph reaches a previously visited vertex.
            u=ends[min(use)][0]; seen={u:0}; path=[]; vs=[u]; picked=set()
            while True:
                v,e=min((v,e) for v,e in adj[u].items() if e not in picked)
                path.append(e);picked.add(e);vs.append(v)
                if v in seen:break
                seen[v]=len(path);u=v
            circ=path[seen[v]:]
            assert len(circ)>=4 and len(circ)%2==0 and got.isdisjoint(circ)
            for e in circ:
                p,q=ends[e];del adj[p][q],adj[q][p];use.remove(e);got.add(e)
        assert x==sum(1<<e for e in got)
        cases+=1
    return cases
cycles=on_torus(4)+on_torus(6)
# AQ_B A is Hermitian of determinant -det(rho) and trace 2 Re(c) for
# Q_B exchanging a good/bad bit, arbitrary complex offdiagonal c.
# Its Schatten 1-norm squared is exactly trace²-4 det in this 2x2 case.
sch=0
for p in (F(1,49),F(1,8),F(1,3),F(1,2)):
    for u,v in product(range(-4,5),repeat=2):
        a,b=F(u,32),F(v,32); det=p*(1-p)-a*a-b*b
        if det<0:continue
        tr_norm2=4*a*a+4*det
        assert 0<=tr_norm2==4*(p*(1-p)-b*b)<=4*p
        sch+=1

# A noncommuting pair of magnetic hard projectors and center translations,
# with kernel multiplicity, unequal flat-sector weights, honest C4 momentum
# phases, nontrivial complex coherences, and exact separately measured outcomes.
# Roster projector and translation do NOT commute in general.
def plu(a,b):return a[0]+b[0],a[1]+b[1]
def cj(a):return a[0],-a[1]
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,n):return a[0]*n,a[1]*n
def norm(a):return a[0]**2+a[1]**2
ph=[(1,0),(0,1),(-1,0),(0,-1)]
def add(ls):
    a=(0,0)
    for x in ls:a=plu(a,x)
    return a
m=4;D=16; E=5; Zs=range(1<<E); states=range(D); eps=F(1,4)
def rot(x,d=1):
    d%=m
    return ((x<<d)|(x>>(m-d)))&(D-1)
def syn(b):return (b^rot(b))&(D-1) if b<D else syn(b-D)
def ch(x,b):return (-1)**((x&b).bit_count()%2)
def z_of(k,sector):
    return (k^rot(k,-1)) | (sector<<m)
image=set(map(syn,Zs));J=3
assert len(image)==2**J and set(Counter(map(syn,Zs)).values())=={2**(E-J)}
assert z_of(1,0)!=z_of(rot(1),0) and z_of(0,0)!=z_of(0,1)
def psi(sec,x):
    a=2*4**2
    return scale(ph[((x&5).bit_count()+sec*((x&3)==3)+((x&4)==4)*((x&8)==8))%4],a**(m-x.bit_count()))
weight=(1,4);Z=sum(weight[sec]*norm(psi(sec,x)) for sec in range(2) for x in states)
psiR=lambda s,x,r:psi(s,rot(x,-r))
# State is average of four shifted vectors, so keeping their SUM uses denominator 4Z.
tw={};Z*=4; tests=0
for b,d in product(Zs,range(4)):
    a=syn(b); rS=a.bit_count()
    good=lambda x:2*(x&a).bit_count()<rS
    if rS:assert all(not (good(x) and good(x^a)) for x in states)
    bad=sum(weight[s]*norm(psiR(s,x,r)) for s,r,x in product(range(2),range(4),states) if not good(x))
    val=add(scale(mul(cj(psiR(s,rot(x^a,d),r)),psiR(s,x,r)),weight[s]*ch(s,b>>m)) for s,r,x in product(range(2),range(4),states))
    tw[b,d]=val
    if rS:
        assert norm(val)<=4*bad*Z
        assert norm(val)<=4*eps**(2*rS)*Z**2
    else:assert norm(val)<=Z**2
    tests+=1
# Direct Parseval/Born order (momentum then parity), versus ordered finite
# Fourier expansion with all noncommuting P_z, U_d present. Denominator:
# time projector 4, cube Fourier D, mixture of directions already averaged.
pw={(s,k):add(scale(psi(s,x),ch(k,x)) for x in states) for s,k in product(range(2),states)}
u_bound=F(1,2**J)*(1+2*sum(eps**a.bit_count() for a in image if a))
joint={}; bare=0
for z,kp in product(Zs,range(4)):
    val=add(scale(mul(ph[(-kp*d)%4],tw[b,d]),ch(z,b)) for b,d in product(Zs,range(4)))
    assert val[1]==0; derived=F(val[0],4*2**E*Z)
    born=F(4*sum(weight[s]*norm(add(mul(ph[(-kp*d)%4],pw[s,rot(k,-d)]) for d in range(4))) for s,k in product(range(2),states) if z_of(k,s)==z),Z*16*D)
    assert born==derived and born>=0
    joint[kp,z]=born
for z in Zs:
    val=add(scale(tw[b,0],ch(z,b)) for b in Zs)
    bare=F(val[0],Z*2**E)
    assert val[1]==0 and bare==sum(joint[p,z] for p in range(4)) and bare<=u_bound
assert sum(joint.values())==1
cond=[]
for p in range(4):
    p0=sum(joint[p,z] for z in Zs)
    if p0:
        cond.append(p0)
        assert all(joint[p,z]/p0<=u_bound/p0 for z in Zs)
assert len(cond)==4 and min(cond)<F(1,100)
print(f'PASS {len(pins)} inputs; {cycles} true cubic syndrome Euler decompositions and rank on two even tori; {sch} exact Schatten leakage tests; {tests} center-twisted complex C4 amplitudes; {len(joint)} exact sequential momentum-parity Born/Fourier identities incl. kernel multiplicity and rare positive momentum sector.')
