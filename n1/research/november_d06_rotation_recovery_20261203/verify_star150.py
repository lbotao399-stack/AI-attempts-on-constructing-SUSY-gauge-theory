import itertools
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import sys

def pin(path, expect):
    b=path.read_bytes()
    got=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    assert got==expect,(path,got,expect)

# Independent exact oriented Wilson plaquette roster, stored links represented by
# (positive basepoint, direction). Quadrants are traversed consistently in each ij.
def step(x,d,s):
    y=list(x); y[d]+=s; y=tuple(y)
    return y,((x if s==1 else y,d),s)
origin=(0,0,0,0)
faces=[]
for i,j in itertools.combinations(range(4),2):
    for si,sj in itertools.product((-1,1),repeat=2):
        walk=[(i,si),(j,sj),(i,-si),(j,-sj)]
        if si*sj==-1: walk=[(j,sj),(i,si),(j,-sj),(i,-si)]
        x=origin; edges={}
        for d,s in walk:
            x,k=step(x,d,s)
            edges[k[0]]=k[1]
        assert x==origin
        faces.append(((i,j),edges))
adj=0
for idx,(plane,e) in enumerate(faces):
    for plane2,f in faces[idx+1:]:
        if plane==plane2 and (shared:=set(e)&set(f)):
            assert len(shared)==1
            k,=shared; assert e[k]==-f[k]; adj+=1
assert adj==24
edges=set()
for d,s in itertools.product(range(4),(-1,1)):
    _,k=step(origin,d,s); edges.add(k[0])
counts={}
for e in edges:
    roster=[p for p,f in faces if e in f]
    assert len(roster)==6
    # row coefficients, actual full strong roster
    mat=[[Q(0) if p==q else Q(0) for q in range(6)] for p in range(6)]
    for p,q in itertools.combinations(range(6),2):
        tp,tq=0 in roster[p],0 in roster[q]
        if tp==tq:
            mat[p][q]=mat[q][p]=Q(-1 if tp else 1,8)*(3 if roster[p]==roster[q] else 1)
    expected=[Q(-7,8) if e[1]==0 else Q(-3,8) if 0 in p else Q(5,8) for p in roster]
    assert list(map(sum,mat))==expected
    groups=[[k for k,v in enumerate(roster) if v==p] for p in dict.fromkeys(roster)]
    assert all(len(g)==2 for g in groups)
    # arbitrary exact transverse vectors obeying sum zero; coordinatewise check.
    for xplus in itertools.product(range(-2,3),repeat=5):
        x=(*xplus,-sum(xplus))
        actual=sum(mat[p][q]*x[p]*x[q]/4 for p,q in itertools.combinations(range(6),2))
        grouped=sum(Q(1 if 0 in roster[p] else -1,128)*(3*(x[p]-x[q])**2-(x[p]+x[q])**2) for p,q in groups)
        assert actual==grouped,(roster,x,actual,grouped)
        row=sum(expected[p]*x[p] for p in range(6))
        assert row==(0 if e[1]==0 else -sum(x[p] for p in range(6) if 0 in roster[p]))
    counts[e]=5**5

# Exact quaternion identities for opposite edge traversal and transported
# tangent-gradient formula in rational planar rotations.
def mul(p,q):
    a,b,c,d=p; e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def neg(v):return tuple(-x for x in v)
def inv(p):return (p[0],*neg(p[1:]))
def dot(p,q):return sum(x*y for x,y in zip(p,q))
def qrat(a,b,c):
    den=1+a*a+b*b+c*c
    return (Q(1-a*a-b*b-c*c,den),Q(2*a,den),Q(2*b,den),Q(2*c,den))
units=[qrat(*v) for v in itertools.product(range(-1,2),repeat=3)]
T=[(Q(0),*tuple(Q(1,2) if j==i else Q(0) for j in range(3))) for i in range(3)]
for u,p,q in zip(units,units[1:]+units[:1],units[2:]+units[:2]):
    a=mul(inv(u),p); b=mul(q,u)
    # First path reads u a. Other reads b u^{-1}; own derivatives opposite.
    gp=[mul(mul(t,u),a)[0] for t in T]
    gq=[mul(mul(b,inv(u)),neg(t))[0] for t in T]
    assert -4*dot(gp,gq)==dot(p[1:],q[1:])
    # Incoming link case: reverse path u^{-1} b and a u, conjugate
    # both to common anchor u-dependent frame.
    gp2=[mul(mul(inv(u),neg(t)),b)[0] for t in T]
    gq2=[mul(mul(a,t),u)[0] for t in T]
    pp=mul(inv(u),b); qq=mul(a,u)
    assert -4*dot(gp2,gq2)==dot(pp[1:],qq[1:])

for k in range(-20,21):
    q=Q(k,7); t=(1-q*q)/(1+q*q); s=2*q/(1+q*q)
    assert t*t+s*s==1
    # n=e0, w=e1, exact geodesic angular tangent at u; a,alpha,orth arbitrary
    u=(t,s,0,0); wu=(-s,t,0,0)
    for alpha,a,orth in itertools.product(range(-2,3),repeat=3):
        p=(alpha,a,orth,0); c=dot(p,u)
        v=tuple(pj-c*uj for pj,uj in zip(p,u))
        assert dot(v,u)==0
        assert dot(v,wu)-a==(t-1)*a-alpha*s
        assert v[2]==orth

if len(sys.argv)>1:
    p=Path(sys.argv[1])
    for name,h in {
       'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
       'ward_radial143.md':'19968dcd04c41c5cb153ebab174f652e394b979c',
       'staple_ward149.md':'0166cdd819781e02cd6d8e347b6b6e9a89790dce',
       'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
       'box_tilt149.md':'4e42d2303679a9017d345c52fab22582cb51692c',
       'smooth_collar148.md':'3a498cfbba873bbcde86c00c5b0bccaee9f3e700',
    }.items():pin(p/name,h)
print('PASS:',adj,'actual adjacent pairs;',sum(counts.values()),'exact complete star/score tests;',len(units)*2,'quaternion orientation tests;',41*125,'geodesic tangent controls')
