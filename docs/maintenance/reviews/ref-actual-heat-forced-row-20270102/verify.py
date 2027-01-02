"""Finite noncommuting path hybrid join and ordered generator checks."""
import itertools
import random
import numpy as np
from scipy.linalg import expm

rng=random.Random(4702)

def mul(a,b): return tuple(a[b[i]] for i in range(len(a)))
def inv(a): return tuple(a.index(i) for i in range(len(a)))
G=list(itertools.permutations(range(3)))
N=6; M=N//2
fine=[((x,y),d) for x in range(N) for y in range(N) for d in (0,1)]
mid=[((x,y),d) for x in range(M) for y in range(M) for d in (0,1)]
def step(x,d,n): return tuple((v+(j==d))%n for j,v in enumerate(x))
def path(e):
    x,d=e; a=tuple(2*v for v in x); return ((a,d),(step(a,d,N),d))
def face(x): return ((x,0),(step(x,0,M),1),(step(x,1,M),0),(x,1))
faces=[face((x,y)) for x in range(M) for y in range(M)]
def coarse(u): return {e:mul(u[path(e)[0]],u[path(e)[1]]) for e in mid}
def hol(v,es):
    a,b,c,d=[v[e] for e in es]; return mul(mul(mul(a,b),inv(c)),inv(d))
hcount=0
for rep in range(90):
    raw={e:rng.choice(G) for e in fine}; repaired=dict(raw)
    groups=[set(rng.sample(fine,rng.randrange(1,12))) for _ in range(4)]
    for e in set.union(*groups): repaired[e]=rng.choice(G)
    S=[{e for e in mid if set(path(e))&group} for group in groups]
    parent=list(range(len(groups)))
    def f(i):
        while i!=parent[i]: i=parent[i]
        return i
    def join(i,j): parent[f(j)]=f(i)
    for i,j in itertools.combinations(range(len(groups)),2):
        if groups[i]&groups[j] or S[i]&S[j] or any(set(p)&S[i] and set(p)&S[j] for p in faces):
            join(i,j)
    roots=sorted(set(map(f,range(len(groups)))))
    vraw,vr=coarse(raw),coarse(repaired)
    for bits in itertools.product((0,1),repeat=len(roots)):
        toggled={e for i,group in enumerate(groups) if bits[roots.index(f(i))] for e in group}
        vu=coarse({e:(repaired[e] if e in toggled else raw[e]) for e in fine})
        assert all(vu[e] in (vraw[e],vr[e]) for e in mid)
        assert all(hol(vu,p) in (hol(vraw,p),hol(vr,p)) for p in faces)
        hcount+=1
rng2=np.random.default_rng(340)
for _ in range(30):
    D0=rng2.normal(size=(5,5))*.2; D1=rng2.normal(size=(5,5))*.2
    r=.37; e0=expm(-r*D0); e1=expm(r*D1); K=e0@e1
    exact=-D0@K+e0@D1@e1
    generator=e0@(D1-D0)@expm(r*D0)
    assert np.max(np.abs(exact-generator@K))<1e-12
print(f'PASS {hcount} noncommuting exact joined hybrid tests; 30 ordered-generator identities')

# Genuine 4D near-identity SU(2) endpoint configurations in the literal doubled
# geometry: all joined hybrids have the actual adjoint plaquette cap.
n=4; m=n//2
rng3=np.random.default_rng(125)
def st(x,d,n): return tuple((v+(j==d))%n for j,v in enumerate(x))
f4=[(x,d) for x in itertools.product(range(n),repeat=4) for d in range(4)]
m4=[(x,d) for x in itertools.product(range(m),repeat=4) for d in range(4)]
def p4(e):
    x,d=e; a=tuple(2*v for v in x); return ((a,d),(st(a,d,n),d))
faces4=[((x,i),(st(x,i,m),j),(st(x,j,m),i),(x,j)) for x in itertools.product(range(m),repeat=4) for i,j in itertools.combinations(range(4),2)]
def su2():
    v=rng3.normal(size=3); v=v/np.linalg.norm(v)
    t=rng3.uniform(-.0008,.0008)
    a=np.cos(t); x,y,z=np.sin(t)*v
    return np.array([[a+1j*z,y+1j*x],[-y+1j*x,a-1j*z]])
def coarse4(u): return {e:u[p4(e)[0]]@u[p4(e)[1]] for e in m4}
def hol4(v,es):
    a,b,c,d=[v[e] for e in es]; return a@b@c.conj().T@d.conj().T
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
def adj(g): return np.array([[np.trace(P[i]@g@P[j]@g.conj().T).real/2 for j in range(3)] for i in range(3)])
h4=0
for trial in range(8):
    u={e:su2() for e in f4}; us=dict(u)
    gr=[set(rng.sample(f4,20)) for _ in range(4)]
    for e in set.union(*gr):us[e]=su2()
    ss=[{e for e in m4 if set(p4(e))&g} for g in gr]
    parent=list(range(4))
    def fi(i):
        while i!=parent[i]:i=parent[i]
        return i
    for i,j in itertools.combinations(range(4),2):
        if gr[i]&gr[j] or ss[i]&ss[j] or any(set(p)&ss[i] and set(p)&ss[j] for p in faces4):parent[fi(j)]=fi(i)
    rr=sorted(set(map(fi,range(4))))
    va,vb=coarse4(u),coarse4(us)
    for bits in itertools.product((0,1),repeat=len(rr)):
        tg={e for i,g in enumerate(gr) if bits[rr.index(fi(i))] for e in g}
        vc=coarse4({e:us[e] if e in tg else u[e] for e in f4})
        for p in faces4:
            a,b,c=hol4(va,p),hol4(vb,p),hol4(vc,p)
            assert min(np.linalg.norm(c-a),np.linalg.norm(c-b))<1e-12
            assert np.linalg.norm(adj(c)-np.eye(3),2)<=1/60
        h4+=1
print(f'PASS {h4} genuine 4D doubled SU(2) joined hybrids, actual Regular cap')
