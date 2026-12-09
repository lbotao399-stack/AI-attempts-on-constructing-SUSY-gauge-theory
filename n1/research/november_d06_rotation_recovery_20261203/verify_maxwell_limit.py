"""Finite exact Gaussian-rational Fourier audit; no convergence claim for the original measure."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product

@dataclass(frozen=True, slots=True)
class G:
    r: Q
    i: Q = Q(0)
    def __add__(self, o):
        o = cast(o); return G(self.r+o.r, self.i+o.i)
    __radd__ = __add__
    def __neg__(self):return G(-self.r,-self.i)
    def __sub__(self,o):return self+-cast(o)
    def __rsub__(self,o):return cast(o)+-self
    def __mul__(self,o):
        o=cast(o);return G(self.r*o.r-self.i*o.i,self.r*o.i+self.i*o.r)
    __rmul__=__mul__
    def star(self):return G(self.r,-self.i)
    def norm2(self):return self.r**2+self.i**2
    def __truediv__(self,o):
        o=cast(o);v=self*o.star();n=o.norm2();return G(v.r/n,v.i/n)
    def __bool__(self):return bool(self.r or self.i)

def cast(x):return x if isinstance(x,G) else G(Q(x))
O=cast(0); I=cast(1)
pairs=list(combinations(range(4),2))
triples=list(combinations(range(4),3))
def zero(m,n):return [[O]*n for _ in range(m)]
def mat(m,n,f):return [[cast(f(i,j)) for j in range(n)] for i in range(m)]
def eye(n):return mat(n,n,lambda i,j:i==j)
def adj(A):return [[x.star() for x in c] for c in zip(*A)]
def mm(A,B):return [[sum(a*b for a,b in zip(r,c,strict=True)) for c in zip(*B)] for r in A]
def sc(a,A):return [[a*x for x in r] for r in A]
def sub(A,B):return [[x-y for x,y in zip(r,s,strict=True)] for r,s in zip(A,B,strict=True)]
def tr(A):return sum(r[i] for i,r in enumerate(A))
def d1(w):
    return mat(6,4,lambda k,l:w[pairs[k][0]] if l==pairs[k][1] else -w[pairs[k][1]] if l==pairs[k][0] else 0)
def d2(w):
    return mat(4,6,lambda k,l:sum((-1)**i*w[t[i]] if t[:i]+t[i+1:]==pairs[l] else O for i in range(3)) if (t:=triples[k]) else O)
def pivot_potential(w,y):
    i=next(i for i,z in enumerate(w) if z)
    def directed(i,j):
        if i==j:return O
        return (1 if i<j else -1)*y[pairs.index(tuple(sorted((i,j))))][0]
    return [[directed(i,j)/w[i]] for j in range(4)]
def mode(w):
    D=d1(w); E=d2(w); Z=[[x] for x in w]; Dstar=adj(D)
    assert mm(D,Z)==zero(6,1)
    assert mm(E,D)==zero(4,4)
    n=sum(x.norm2() for x in w)
    if not n:
        assert D==zero(6,4) and E==zero(4,6)
        return zero(6,6)
    assert mm(Dstar,D)==sub(sc(n,eye(4)),mm(Z,adj(Z)))
    P=sc(1/n,mm(D,Dstar))
    assert adj(P)==P and mm(P,P)==P
    assert mm(P,D)==D and mm(E,P)==zero(4,6)
    assert tr(P)==cast(3)
    # Idempotent exact over Q(i) implies trace = rank. Construct explicit
    # exact primitive for ALL 6 projected basis columns; not merely one.
    for k in range(6):
        y=[[r[k]] for r in P]
        assert mm(D,pivot_potential(w,y))==y
    return P

roots=[I,G(Q(0),Q(1)),-I,G(Q(0),Q(-1))]
Pavg=zero(6,6)
cnt=0
for phase in product(roots,repeat=4):
    P=mode(tuple(z-I for z in phase));cnt+=1
    Pavg=sub(Pavg,sc(-Q(1,4**4),P))
assert all(Pavg[k][k]==cast(Q(1,2)*(1-Q(1,4**4))) for k in range(6))
print(f"PASS {cnt} exact periodic modes including k=0: Gram, Bianchi, rank/trace, adjoint, primitive")
# The exact symbol identities hold beyond roots of unity and test individual
# component permutations as well as cancellation of arbitrary phases.
rich=[I,G(Q(3,5),Q(4,5)),G(Q(-5,13),Q(12,13)),G(Q(0),Q(-1))]
for phase in product(rich,repeat=4):
    mode(tuple(z-I for z in phase))
print("PASS 256 additional rational phase modes (not asserted to lie on a periodic q-grid)")
# Orthogonal Gaussian covariance 4P, finite torus average omits the zero mode.
variance=4*Pavg[0][0].r
assert variance==2*(1-Q(1,4**4))
energy=6*3*variance/8
assert energy==Q(9,2)*(1-Q(1,4**4))
# If a nonzero independent harmonic variance is added, the rank-3
# nonzero frequencies stay unchanged, but the linear strip bound fails.
for v,C in product([Q(1,1000),Q(4,7),Q(100)], [Q(0),Q(7,3),Q(123)]):
    j=C//v+1
    assert j*j*v>C*j
print("PASS normalization and 9 exact harmonic-exclusion controls")
