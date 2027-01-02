"""Literal 4D hard copy pullback: finite exact group identities/marked derivatives."""
import numpy as np
import itertools
from scipy.linalg import expm
rng=np.random.default_rng(85)
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
def su2():
    v=rng.normal(size=3); v=v/np.linalg.norm(v); t=rng.uniform(-1,1)
    return expm(1j*t*sum(x*s for x,s in zip(v,P)))
def adj(U,X):return U@X@U.conj().T
I=np.eye(2,dtype=complex)
N=2; n=2*N
mid=[(x,d) for x in itertools.product(range(N),repeat=4) for d in range(4)]
def step(x,d,n):return tuple((a+(k==d))%n for k,a in enumerate(x))
def path(e):
    x,d=e; a=tuple((2*v+1)%n for v in x);return ((a,d),(step(a,d,n),d))
assert len(set(e for j in mid for e in path(j)))==2*len(mid)
V={j:su2() for j in mid}
fine=[(x,d) for x in itertools.product(range(n),repeat=4) for d in range(4)]
U={e:I.copy() for e in fine}
for j in mid:U[path(j)[1]]=V[j]
def hard(uu):return {j:uu[path(j)[0]]@uu[path(j)[1]] for j in mid}
assert all(np.max(abs(hard(U)[j]-V[j]))<1e-14 for j in mid)
eps=.13; checks=0
for j in mid:
    e1,e2=path(j)
    for col in P:
        X=1j*col
        for e in (e1,e2):
            marked=dict(U);marked[e]=expm(eps*X)@U[e]
            h=hard(marked)
            assert np.max(abs(h[j]-expm(eps*X)@V[j]))<1e-12
            assert all(np.max(abs(h[k]-V[k]))<1e-13 for k in mid if k!=j)
            checks+=1
        A=V[j].conj().T; B=I
        assert np.max(abs(A@expm(eps*X)@B-expm(eps*adj(A,X))@A@B))<1e-12
        assert np.max(abs((expm(eps*X)@V[j]).conj().T-expm(-eps*adj(V[j].conj().T,X))@V[j].conj().T))<1e-12
        checks+=2
# Nonparent mark leaves all MID links unchanged.
nonparent=next(e for e in fine if all(e not in path(j) for j in mid))
uu=dict(U);uu[nonparent]=expm(.2j*P[0])@U[nonparent]
assert all(np.max(abs(hard(uu)[j]-V[j]))<1e-13 for j in mid)
for _ in range(40):
    A,B,g0,g1,g2=su2(),su2(),su2(),su2(),su2();X=1j*P[rng.integers(3)]
    Ap=g0@A@g1.conj().T;Bp=g1@B@g2.conj().T
    assert np.max(abs(Ap@Bp-g0@A@B@g2.conj().T))<1e-12
    assert np.max(abs(adj(Ap,adj(g1,X))-adj(g0,adj(A,X))))<1e-12
print(f'PASS {checks} literal 4D copied hard parent/color/negative checks, nonparent zero, 40 gauge transports')
