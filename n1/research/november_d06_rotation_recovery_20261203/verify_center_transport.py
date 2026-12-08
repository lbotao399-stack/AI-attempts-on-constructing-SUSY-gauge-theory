"""Exact finite checks for 4D center disagreement geometry and price algebra."""
from itertools import product, combinations
from collections import defaultdict, deque, Counter
from fractions import Fraction as F
from random import Random
from math import comb
rng=Random(842026)
counts=dict(cube_boundary=0,adjacent=0,witnesses=0,small_pair=0,
            coboundary=0,components=0,small_components=0,
            plane=0,incidence=0,jets=0,cosine=0,variance=0,scaling=0)
axes=range(4)
pairs=list(combinations(axes,2)); triples=list(combinations(axes,3))
def check_lattice(N):
    sites=list(product(range(N),repeat=4))
    def move(x,a,s=1):
        y=list(x);y[a]=(y[a]+s)%N;return tuple(y)
    faces=[(x,p) for x in sites for p in pairs]
    cubes=[(x,t) for x in sites for t in triples]
    inc=defaultdict(set)
    cubefaces={}
    for x,t in cubes:
        cf=[]
        for a in t:
            p=tuple(k for k in t if k!=a)
            cf += [(x,p),(move(x,a),p)]
        assert len(set(cf))==6
        cubefaces[x,t]=set(cf)
        for f in cf: inc[f].add((x,t))
        counts['cube_boundary']+=1
    for f in faces:
        assert len(inc[f])==4
        others=[cubefaces[c]-{f} for c in inc[f]]
        assert all(len(s)==5 for s in others)
        assert len(set.union(*others))==20
        x,p=f
        # A second face in p's same oriented plane (fixed transverse coords)
        # cannot lie in the four incident cube boundaries.
        def plane(f):
            y,q=f
            return q,tuple(y[k] for k in axes if k not in q)
        same={g for g in faces if plane(g)==plane(f)}-{f}
        assert not (same & set.union(*others))
        assert all(any(a in h[1] for a in p) for s in others for h in s)
        counts['adjacent']+=1
        counts['small_pair']+=len(same)
        # Translation symmetry: exhaust all 5^4 witness choices once per plane type.
        if x==(0,0,0,0):
            for ws in product(*others):
                assert len(set(ws))==4
                ax=Counter(a for g in ws for a in g[1])
                assert sum(ax[a] for a in p)>=4
                assert max(2+ax[a] for a in p)>=4
                counts['witnesses']+=1
    # Exact cochain boundaries of arbitrary sparse or dense link sign edits.
    per_face_edges={}
    link_faces=defaultdict(set)
    for x,p in faces:
        a,b=p
        es={(x,a),(move(x,a),b),(move(x,b),a),(x,b)}
        assert len(es)==4
        per_face_edges[x,p]=es
        for e in es:link_faces[e].add((x,p))
    all_links=list(link_faces)
    assert len(all_links)==4*N**4
    for e,fs in link_faces.items():
        assert len(fs)==6
        counts['incidence']+=1
    edit_lists=[[e] for e in all_links[:64]]
    edit_lists += [rng.sample(all_links,k) for k in (2,3,4,8,12,32,64) for _ in range(16)]
    edit_lists += [[e for e in all_links if rng.randrange(2)] for _ in range(8)]
    for edits in edit_lists:
        closed=set()
        for e in edits:closed ^= link_faces[e]
        for cf in cubefaces.values():assert len(cf&closed)%2==0
        counts['coboundary']+=1
        unseen=set(closed)
        while unseen:
            f=unseen.pop(); part={f}; q=deque([f])
            while q:
                g=q.popleft()
                for c in inc[g]:
                    for h in cubefaces[c]&unseen:
                        q.append(h);part.add(h);unseen.remove(h)
            # Each connected component is itself a closed 2-cochain:
            # all incident active faces of a cube belong to same component.
            touched={c for f in part for c in inc[f]}
            assert all(len(cubefaces[c]&part)%2==0 for c in touched)
            na=Counter(a for f in part for a in f[1])
            assert sum(na.values())==2*len(part)
            assert max(na.values())>=4
            counts['components']+=1
            pp=Counter(plane(f) for f in part)
            for p in pairs:
                vals=[]
                for v in product(range(N),repeat=2):
                    vals.append(pp[p,v]%2)
                assert len(set(vals))==1
                counts['plane']+=len(vals)
            if len(part)<=6:
                assert len(part)==6 and not any(x%2 for x in pp.values())
                # For every face the same-plane mate and four disjoint cube witnesses exist.
                for f in part:
                    assert any(g!=f and plane(g)==plane(f) for g in part)
                    assert all((cubefaces[c]-{f})&part for c in inc[f])
                counts['small_components']+=1
for N in (3,4,5):check_lattice(N)

# Incidence and pigeonhole arithmetic without geometric assumptions hidden.
for n in range(7,25):
    for a,b,c in product(range(0,n+1),repeat=3):
        d=2*n-a-b-c
        if 0<=d<=n:
            assert max(a,b,c,d)>=4
            counts['incidence']+=1

# Cosine Taylor numerical certificates; alternating-series analytic validity
# remains a hand-proof obligation, not a floating evaluation.
x=F(3,2)
assert 1-x*x/2+x**4/24-x**6/720 > F(1,16)
y=F(3,10)
d=1-(1-y*y/2+y**4/24)
assert d==F(17865,400000)
energy=F(15,16)+20*d
assert energy==F(7323,4000)
κ=F(15,16)*energy
assert κ==F(109845,64000) and 4*κ-6==F(55380,64000)>0
counts['cosine']+=4
# C² splice to |c|; polynomial derivatives certified coefficientwise.
for δ in (F(1,16),F(1,8),F(2,3),F(5,7)):
    def J(c):return δ*(F(3,8)+F(3,4)*(c/δ)**2-F(1,8)*(c/δ)**4)
    def D(c):return F(3,2)*(c/δ)-F(1,2)*(c/δ)**3
    def DD(c):return F(3,2)*(1-(c/δ)**2)/δ
    assert [J(-δ),J(δ),D(-δ),D(δ),DD(-δ),DD(δ)]==[δ,δ,-1,1,0,0]
    counts['jets']+=6
    for q in range(-32,33):
        c=δ*F(q,32)
        assert J(-c)==J(c) and D(-c)==-D(c) and DD(-c)==DD(c)
        assert J(c)>=abs(c) and abs(D(c))<=1 and DD(c)>=0
        # explicit gap factor δ(1-|c|/δ)^3(3+|c|/δ)/8.
        r=abs(c)/δ
        assert J(c)-abs(c)==δ*(1-r)**3*(3+r)/8
        counts['jets']+=1
# Independent-copy covariance identity, exact normalized arbitrary finite law.
for n in range(2,13):
    for _ in range(24):
        w=[F(rng.randrange(1,10)) for _ in range(n)];Z=sum(w)
        w=[a/Z for a in w]
        f=[F(rng.randrange(-8,9),rng.randrange(1,5)) for _ in w]
        g=[F(rng.randrange(-8,9),rng.randrange(1,5)) for _ in w]
        cov=sum(a*x*y for a,x,y in zip(w,f,g))-sum(a*x for a,x in zip(w,f))*sum(a*y for a,y in zip(w,g))
        assert 2*cov==sum(w[i]*w[j]*(f[i]-f[j])*(g[i]-g[j]) for i,j in product(range(n),repeat=2))
        counts['variance']+=1
for _ in range(300):
    a,β,l=[F(rng.randrange(1,17),rng.randrange(1,11)) for _ in range(3)]
    assert a*a*β**2*(β**5*l)**4==a*a*β**22*l**4
    counts['scaling']+=1
print('PASS exact center transport geometry and algebra:',counts)
