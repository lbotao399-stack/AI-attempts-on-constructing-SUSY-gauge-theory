"""Exact finite guards for R130; run in repository layout, no numerical limit fit."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from hashlib import sha1

HERE = Path(__file__).resolve().parent

def pin(name, wanted):
    p=HERE/name
    b=p.read_bytes()
    actual=sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
    assert actual == wanted,(p,actual,wanted)

PINS={
    "screw_density128.md":"cfd2e8ce1e784267a3c4863f756fe414720a9cb5",
    "screw128.md":"fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c",
    "dense_annulus129.md":"7c0ccf958c34e7de3eb66174c03c8835722dbfbc",
    "dense_bridge129.md":"34d939677164e4aa575f9c008763cc22d6a5e2ad",
    "dense_annulus_review129.md":"00e6d380fc0f55c280e60324b38f2583bfd820ed",
    "transverse127.md":"7fcbf84750065b04351366451efb5d6a6115f372",
}
for path, expected in PINS.items(): pin(path,expected)

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def neg(a): return (-a[0],-a[1])
def conj(a): return (a[0],-a[1])
def scale(a,s): return (a[0]*s,a[1]*s)
def abs2(a): return a[0]*a[0]+a[1]*a[1]
ZERO=(F(0),F(0))
ONE=(F(1),F(0))

def poly_mul(p,q):
    c=[ZERO]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): c[i+j]=add(c[i+j],mul(a,b))
    return c

def poly_pow(p,n):
    x=[ONE]
    for _ in range(n): x=poly_mul(x,p)
    return x

# Stereographic rational unit quaternions, genuine noncommuting color matrices.
# SU(2) column basis matrices use a,b, -conj b, conj a.
pw_checks=0; adj_checks=0
for x,y,z in product(range(-2,3),repeat=3):
    q=x*x+y*y+z*z; den=1+q
    a=(F(1-q,den),F(2*x,den)); b=(F(2*y,den),F(2*z,den))
    assert abs2(a)+abs2(b)==1
    # adjoint character of SU(2) = (2 Re a)^2-1.
    J=1-(4*a[0]*a[0]-1)/3; I=1-a[0]
    assert J==F(4,3)*(1-a[0]*a[0]) and 0<=J<=F(8,3)*I
    adj_checks+=1
    for n in range(7):
        total=F(0)
        for k in range(n+1):
            col=poly_mul(poly_pow([a,neg(conj(b))],n-k),
                         poly_pow([b,conj(a)],k))
            norm=sum(abs2(c)*F(comb(n,k),comb(n,i)) for i,c in enumerate(col))
            assert norm==1
            total+=norm*(n+1)
            pw_checks+=1
        assert total==(n+1)**2

face_checks=0; roster_checks=0
def addmod(x,y,n): return tuple((a+b)%n for a,b in zip(x,y))
def shift(x,i,n): return addmod(x,tuple(int(j==i) for j in range(3)),n)
for n in (4,6,8):
    sites=list(product(range(n),repeat=3))
    fresh={}
    for x in sites:
        if x[0]==n-1: continue
        for i in (1,2):
            y=shift(x,0,n)
            ed=(y,i); old=(x,i)
            assert y[0]==x[0]+1 and ed not in fresh
            fresh[ed]=(old,(x,0),(shift(x,i,n),0))
    assert len(fresh)==2*(n-1)*n*n
    pending=set(fresh)
    for ed in sorted(fresh,key=lambda e:-e[0][0]):
        # A fresh variable from this layer cannot appear in an earlier-layer chosen face.
        old,link1,link2=fresh[ed]
        assert old[0][0]<ed[0][0] and link1[1]==link2[1]==0
        pending.remove(ed)
        for e in pending:
            assert ed not in fresh[e]
        face_checks+=1

    # True geometrical shifts on full link rosters; aperiodicity and distinct-label support guard.
    roster={(x,i):3*j+i for j,x in enumerate(sites) for i in range(3)}
    orbit={}
    for d in sites:
        r=tuple(roster[(addmod(x,d,n),i)] for x in sites for i in range(3))
        assert r not in orbit
        orbit[r]=d
        if d!=(0,0,0):
            assert sum(a!=roster[(x,i)] for a,(x,i) in zip(r,product(sites,range(3))))==3*n**3
        roster_checks+=1

# Verify exactly in the N=4 geometrical orbit (one axis character), with ordinary signed
# internal unitary phases modeling AP transport retained inside each block. The roster
# projector identities depend on the shift, not on internal transport phases.
N=4
phase=[ONE,(F(0),F(1)),neg(ONE),(F(0),F(-1))]
rephase_checks=0; blindness_checks=0
for k,d,t in product(range(N),repeat=3):
    z=phase[(k*t)%N]
    w=phase[(k*((t+d)%N))%N]
    c=phase[(k*d)%N]
    assert w==mul(c,z)
    for a in (ONE,(F(2,3),F(5,7)),(F(-1,2),F(4,5))):
        assert mul(mul(w,a),conj(z))==mul(c,a)
        assert mul(mul(z,a),conj(z))==a
        rephase_checks+=1
# Mixed orbit state with arbitrary complex offdiagonals in a true positive Gram.
# Test any diagonal-in-roster observable on the orbit (e.g. small-support A with
# offdiagonal translated blocks structurally zero). The character shifts exactly.
for k in range(N):
    v=[(F(t+1,7),F(3-t,11)) for t in range(N)]
    vp=[mul(phase[(k*t)%N],v[t]) for t in range(N)]
    for d in range(N):
        old=ZERO; new=ZERO
        for t in range(N):
            # U_d sends |t> to |t+d>. The cyclic expectation is conj(v[t+d])*v[t].
            u=(F(-1 if d%2 else 1),F(0)) # allowed common internal unitary factor
            old=add(old,mul(u,mul(conj(v[(t+d)%N]),v[t])))
            new=add(new,mul(u,mul(conj(vp[(t+d)%N]),vp[t])))
        assert new==mul(phase[(-k*d)%N],old)
        blindness_checks+=1
    for a in product(range(3),repeat=N):
        assert sum(F(t)*abs2(x) for t,x in zip(a,v))==sum(F(t)*abs2(x) for t,x in zip(a,vp))
        blindness_checks+=1

print(f"PASS {len(PINS)} source pins; {adj_checks} exact adjoint curvature identities; {pw_checks} SU2 normalized symmetric-power column identities; {face_checks} triangular fresh-face reverse elimination guards; {roster_checks} actual geometric roster shifts; {rephase_checks} scalar phase identities and {blindness_checks} orbit-character/diagonal-observable tests.")
