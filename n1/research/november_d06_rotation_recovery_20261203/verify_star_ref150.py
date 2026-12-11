"""Independent exact actual stored-link and complete-star check for R150."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from functools import reduce
from pathlib import Path
import hashlib, sys

I=(Q(1),Q(0),Q(0),Q(0))
basis=[tuple(Q(i==j) for i in range(4)) for j in range(4)]
def mul(p,q):
    a,b,c,d=p; e,f,g,h=q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
def inv(p): return p[0],-p[1],-p[2],-p[3]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(c,a): return tuple(c*x for x in a)
def prod(a): return reduce(mul,a,I)
def qrat(a,b,c):
    z=1+a*a+b*b+c*c
    return (Q(1-a*a-b*b-c*c,z), Q(2*a,z), Q(2*b,z), Q(2*c,z))
def path(steps):
    x=(0,0,0,0)
    out=[]
    for d,s in steps:
        y=tuple(v+(s if k==d else 0) for k,v in enumerate(x))
        out.append(((x if s==1 else y,d),s))
        x=y
    assert x==(0,0,0,0)
    return out

faces=[]
for i,j in combinations(range(4),2):
    for si,sj in product((-1,1),repeat=2):
        st=[(i,si),(j,sj),(i,-si),(j,-sj)]
        if si*sj==-1: st=list(reversed([(d,-s) for d,s in st]))
        faces.append(((i,j),path(st)))
edges={k for _,p in faces for k,_ in p}
incident={e for e in edges if e[0]==(0,0,0,0) or tuple(v+int(i==e[1]) for i,v in enumerate(e[0]))==(0,0,0,0)}
assert len(faces)==24 and len(incident)==8
rng=Random(4477)
adj=star=0
for _ in range(12):
    U={e:qrat(*(rng.randrange(-4,5) for i in range(3))) for e in sorted(edges)}
    def quat(p,e=None,trial=None):
        return prod([(trial if k==e else U[k]) if s==1 else inv(trial if k==e else U[k]) for k,s in p])
    def grads(p,e):
        vals=[]
        for a in basis[1:]:
            vals.append(prod([scale(Q(1,2),mul(a,U[k])) if k==e and s==1 else scale(Q(-1,2),mul(inv(U[k]),a)) if k==e else U[k] if s==1 else inv(U[k]) for k,s in p])[0])
        return tuple(vals)
    P=[quat(p) for _,p in faces]
    # Exact full actual link dictionary, not isolated independently selected face derivatives.
    for e in incident:
        fi=[i for i,(_,p) in enumerate(faces) if e in [k for k,_ in p]]
        assert len(fi)==6
        staple={i:tuple(quat(faces[i][1],e,v)[0] for v in basis) for i in fi}
        S=tuple(sum(staple[i][d] for i in fi) for d in range(4))
        r2=dot(S,S)
        if not r2:continue
        At={i:sub(staple[i],scale(dot(staple[i],S)/r2,S)) for i in fi}
        assert all(sum(At[i][d] for i in fi)==0 for d in range(4))
        G=Q(0); row={i:Q(0) for i in fi}
        for i,j in combinations(fi,2):
            pl1,pl2=faces[i][0],faces[j][0]
            x=0 in pl1; y=0 in pl2
            c=(Q(-1 if x else 1,8)+Q(-1 if y else 1,8))/2
            if pl1==pl2:
                g1,g2=grads(faces[i][1],e),grads(faces[j][1],e)
                assert dot(P[i][1:],P[j][1:])==-4*dot(g1,g2)
                # Extract cross coefficient from literal 2 times self coefficient.
                c += Q(1 if x else -1,16)*(-4)
                adj+=1
            G+=c*dot(At[i],At[j])/4
            row[i]+=c; row[j]+=c
        grouped=Q(0)
        for p in {faces[i][0] for i in fi}:
            i,j=[k for k in fi if faces[k][0]==p]
            D=sub(At[i],At[j]); B=add(At[i],At[j])
            grouped+=Q(1 if 0 in p else -1,128)*(3*dot(D,D)-dot(B,B))
        assert G==grouped
        score=tuple(Q(rng.randrange(-4,5)) for _ in range(4))
        lhs=sum(row[i]*dot(score,At[i]) for i in fi)
        rhs=0 if e[1]==0 else -sum(dot(score,At[i]) for i in fi if 0 in faces[i][0])
        assert lhs==rhs
        mscore=sum(Q(-1 if 0 in faces[i][0] else 1,64)*dot(score,At[i]) for i in fi)
        assert mscore==(0 if e[1]==0 else -sum(dot(score,At[i]) for i in fi if 0 in faces[i][0])/32)
        star+=1

d=Path(sys.argv[1])
for fn,sha in {"ward141.md":"39ee8a6a75d999ead31524edeff52e23edb398d1","ward_radial143.md":"19968dcd04c41c5cb153ebab174f652e394b979c","staple_ward149.md":"0166cdd819781e02cd6d8e347b6b6e9a89790dce","clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4","box_tilt149.md":"4e42d2303679a9017d345c52fab22582cb51692c","smooth_collar148.md":"3a498cfbba873bbcde86c00c5b0bccaee9f3e700"}.items():
    b=(d/fn).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==sha
print("PASS independently assembled stored-field fixture:",adj,"adjacency sign tests;",star,"actual full-star energy and score identities; six input Git pins.")
