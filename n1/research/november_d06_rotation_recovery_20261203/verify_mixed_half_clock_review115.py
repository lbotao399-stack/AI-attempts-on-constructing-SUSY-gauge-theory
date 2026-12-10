#!/usr/bin/env python3
"""Independent alternating real C/K history fixture. Finite exact algebra only."""
from fractions import Fraction as Q
from itertools import product

def I(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def matmul(a, b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]

def chain(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = matmul(out,x)
    return out

def power(a,k):
    out = I(len(a))
    for _ in range(k):
        out = matmul(out,a)
    return out

def trace(a):
    return sum(a[i][i] for i in range(len(a)))

def diag(xs):
    n = len(xs)
    return [[xs[i] if i==j else 0 for j in range(n)] for i in range(n)]

def shifted(a,b):
    return [[x-b*int(i==j) for j,x in enumerate(r)] for i,r in enumerate(a)]

def sum_raw(Cdiag,K,fdiag,GK,N,t):
    n = len(Cdiag)
    total=0
    for h in product(range(n), repeat=N):
        # Literal marked histories, including t=0 and t=N−1 nearest pairs.
        v=fdiag[h[0]]
        for k,j in enumerate(h):
            jp=h[(k+1)%N]
            v *= Cdiag[j] * (GK[j][jp] if k==t else K[j][jp])
        total += v
    return total

def dsum(H,O,N):
    return trace(chain(power(H,N),O,O)) - trace(chain(power(H,N-1),O,H,O))

# Positive rational K=S², with S symmetric positive definite, C=M² strictly positive.
# G is a real central multiplier for this finite analogue (polynomial in K),
# f is a real site mark. Ensure they do not commute and both C and K are nontrivial.
fixtures = [
    ([[4,1],[1,3]],[2,3],[5,-2],3),
    ([[5,1,1],[1,4,2],[1,2,6]],[1,2,4],[3,-2,1],14),
    ([[6,2,1],[2,7,1],[1,1,4]],[2,1,3],[-3,4,1],12),
    ([[2,1,0],[1,4,1],[0,1,3]],[3,2,1],[0,4,-1],8),
]
nhistory=ntrace=nfft=nzero=nwrong=0
for S,mdiag,fdiag,b in fixtures:
    Cdiag=[m*m for m in mdiag]
    C=diag(Cdiag)
    f=diag(fdiag)
    M=diag(mdiag)
    K=matmul(S,S)
    G=shifted(K,b)
    GK=matmul(G,K)
    assert matmul(G,K)==matmul(K,G)
    assert matmul(C,K)!=matmul(K,C)
    assert matmul(G,f)!=matmul(f,G)
    X=chain(S,C,S)
    T=chain(M,K,M)
    S_f=chain(S,C,f,S)
    for N in (2,4,6,8,12):
        Z=trace(power(X,N))
        assert Z==trace(power(T,N))
        mixed=[]
        for t in range(N):
            r=trace(chain(power(X,N-t-1),S_f,power(X,t),G))
            c=trace(chain(C,f,K,power(matmul(C,K),t),G,power(matmul(C,K),N-t-1)))
            assert r==c
            # A differently assembled site-placed exact trace with a marked edge.
            r2=trace(chain(f,power(T,t),M,GK,M,power(T,N-t-1)))
            assert r2==r
            ntrace+=1
            if N<=6:
                assert sum_raw(Cdiag,K,fdiag,GK,N,t)==r
                nhistory+=1
            mixed.append(r)
        assert mixed==mixed[::-1]
        Df=dsum(T,f,N)
        Dg=dsum(X,G,N)
        assert Df>=0 and Dg>=0
        # N even, Nyquist u=pi. This must vanish for every mixed real half-clock pair.
        assert sum((-1)**t*v for t,v in enumerate(mixed))==0
        nzero+=1
        # An incorrect equal-clock mark fG at site placement normally loses the half shift.
        bad=[trace(chain(power(T,N-t),f,power(T,t),G)) for t in range(N)]
        if sum((-1)**t*v for t,v in enumerate(bad))!=0:
            nwrong+=1
        # The pi/2 hard pair, exactly rational real/imaginary parts for e^{-i pi/2}.
        if N%4==0:
            re=sum(mixed[t] for t in range(0,N,4))-sum(mixed[t] for t in range(2,N,4))
            im=sum(mixed[t] for t in range(3,N,4))-sum(mixed[t] for t in range(1,N,4))
            assert re==im
            assert re*re+im*im <= 16**2*Df*Dg
            nfft += 2  # both pi/2 and 3pi/2, conjugate
assert nwrong>0
print(f"PASS: {nhistory} direct complete histories; {ntrace} independent site and midpoint traces; {nfft} hard mixed f-sum checks; {nzero} Nyquist zeros; {nwrong} wrong-placement controls")

# Second independent exact regression: literal central scalar spectator in the
# two-cut electric Laplacian identity, using group Haar polynomial moments.
# S^3 is SU(2); q_l=(1/4)Δ_{S^3} in the pinned angular normalization.
import sympy as sp
from functools import lru_cache
from math import prod, factorial
w,x,y,z = ss=sp.symbols("w x y z")
def euler(a):
    return sum(v*sp.diff(a,v) for v in ss)
def lap(a):
    return (sum(sp.diff(a,v,2) for v in ss)-euler(euler(a))-2*euler(a))/4
def innergrad(a,b):
    return (sum(sp.diff(a,v)*sp.diff(b,v) for v in ss)-euler(a)*euler(b))/4
@lru_cache(None)
def m4(powers):
    if any(n%2 for n in powers):
        return 0
    return Q(prod(prod(range(1,n,2)) for n in powers),prod(range(4,4+sum(powers),2)))
def haar(v):
    return sum(c*m4(p) for p,c in sp.Poly(v,*ss).terms())
# Outer endpoints unit quaternions i,k, not commuting. Their scalar kernel
# exponents at the middle quaternion are x,z. Positive C and nonconstant f.
p,m=x,z
T=p+m
C=7+2*x+3*y*z+x*y
f=1+w*w-x+2*z*z
Cf=C*f
def ca(a,n):
    return 0 if n<0 else haar(a*T**n)/factorial(n)
delta=sp.expand(C*lap(f)+2*innergrad(f,C))
assert sp.expand(lap(Cf)-f*lap(C)-delta)==0
nonzero=0
for n in range(9):
    lhs=ca(Cf*innergrad(p-m,p-m),n-2)
    # The full actual electric double-side derivative and repeated-trace pieces.
    no_contact=(2*ca(Cf*(innergrad(p,p)+innergrad(m,m)),n-2) +
                2*ca(Cf*lap(T),n-1) +
                Q(3,4)*ca(Cf*T,n-1)-ca(f*lap(C),n))
    contact=-ca(delta,n)
    assert lhs==no_contact+contact,(n,lhs,no_contact,contact)
    nonzero += int(contact!=0)
assert nonzero>0
# A misspecified contact sign must fail whenever the contact is nonzero.
print(f"PASS: exact central-site Haar mixed contact beta^0..8; {nonzero} nonzero omitted/sign-reversed-contact controls")
