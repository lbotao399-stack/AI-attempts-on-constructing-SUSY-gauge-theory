"""Independent finite arithmetic review; not Wilson analytical verification."""
from fractions import Fraction as Q
from itertools import product
from math import prod

G=list(product((0,1),repeat=3))
char=lambda k,d:(-1)**sum(a*b for a,b in zip(k,d))

# Equal top at odd Hamming weight (all these labels even fermion parity
# when embedded in N even, antipodal modes). All planar traces >=0 at
# every power, yet joint zero absent from top. The lower zero state
# makes the full operator strictly positive on these five states.
for J in (3,5,6,100):
    eig={k:(Q(1) if sum(k)%2 else Q(1,2) if not any(k) else Q(0)) for k in G}
    traces={d:sum(eig[k]**J*char(k,d) for k in G) for d in G}
    assert all(v>=0 for d,v in traces.items() if 0 in d)
    assert traces[(1,1,1)]<0 and eig[(0,0,0)]<max(eig.values())
    for s in range(3):
        pair=[k for k in G if all(k[i]==0 for i in range(3) if i!=s)]
        assert max(eig[k] for k in pair)==1

# Another abstract model with unique exact zero top, all-J all-screw positivity
# but robust high-momentum thermal mass. Unlike factorized example, a single
# nonzero antipodal sector suffices; symmetric variant includes all 7 others.
for N in (2,4,8,16,32,128):
    s=Q(N-1,N)
    eig={k:(Q(1) if not any(k) else s) for k in G}
    for J in (1,3,N,2*N):
        for d in G:
            trace=sum(eig[k]**J*char(k,d) for k in G)
            assert trace==(1+7*s**J if not any(d) else 1-s**J)>0
    hi=sum(eig[k]**N for k in G if k[0])/sum(x**N for x in eig.values())
    assert hi==4*s**N/(1+7*s**N) and hi>=Q(1,3)

# No need for reality in symmetrized Fourier bound: exact Gaussian-integer
# characters on Z4^3 with arbitrary coherent-parity distribution.
def unit_pow(j):
    return ((1,0),(0,1),(-1,0),(0,-1))[j%4]
G4=list(product(range(4),repeat=3))
allowed=[k for k in G4 if len({i%2 for i in k})==1]
w={k:Q(i+1) for i,k in enumerate(allowed)}
Z=sum(w.values()); p={k:w.get(k,Q(0))/Z for k in G4}
fr={d:sum(p[k]*unit_pow(sum(a*b for a,b in zip(k,d)))[0] for k in G4) for d in G4}
eps=max(Q(0),-min(fr.values()))
for k in G4:
    neg=tuple((-i)%4 for i in k)
    avg=(p[k]+p[neg])/2
    diff=sum(fr[d]*(1-unit_pow(sum(a*b for a,b in zip(k,d)))[0]) for d in G4)/len(G4)
    assert diff==p[(0,0,0)]-avg and diff>=-2*eps
assert p[(0,0,0)]>=Q(1,len(allowed))-2*eps

# Rectangular mesh bound near origin for periodic and AP scalar modes.
for shape in ((6,6,6,6),(8,32,6,8),(6,6,2000,6),(128,64,32,16)):
    for eps in (Q(1,100),Q(1,16),Q(1,3)):
        for ap in (0,1):
            counts=[]
            for n in shape:
                points=[Q(2*j+ap,2*n) for j in range(n)]
                c=sum(min(x,1-x)<=eps for x in points)
                assert c<=2*eps*n+2
                counts.append(c)
            assert Q(prod(counts),prod(shape))<=16*(eps+Q(1,min(shape)))**4

# Exact mass-independent occupancy factors; canonical positive density
# congruence reduces to these diagonal products. This finite fixture does
# not assume powers preserve Loewner order.
bs=[Q(1),Q(3,2),Q(2),Q(4),Q(7)]
for beta in (8,32,100):
    h=Q(1,beta); m=-Q(2,beta)
    for occ in product((0,1),repeat=len(bs)):
        f=lambda mass:prod(b+mass for b,o in zip(bs,occ) if not o)
        ratio=f(m)/f(h)
        assert (1-Q(3,beta))**len(bs)<=ratio<=1

print("PASS: odd-Hamming planar-only top, all-power full-positive eight-sector thermal obstruction, asymmetric coherent-parity Fourier symmetrization, rectangular meshes, canonical mass factors")
