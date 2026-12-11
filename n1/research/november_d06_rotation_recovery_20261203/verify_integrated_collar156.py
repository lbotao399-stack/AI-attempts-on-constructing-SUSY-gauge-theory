"""Exact finite bank/orbit/entropy identities; no continuum or mixing estimate."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import product
from pathlib import Path
import sys

base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
pins = {
    "replica_seam151.md": "c19ba555723f149a20d7c32ae2a0d05fbd909601",
    "replica_routing152.md": "8fd60d0008fe61625f560c90957e5d18fd47f431",
    "patch_exchange153.md": "8e71962031e089760c9cbe64275a8aa2807d431c",
    "alternating_splice154.md": "fd468f203321c90db5658cfe7b15f7c059d2ac46",
}
for f, expected in pins.items():
    data = (base / f).read_bytes()
    assert sha1(("blob %d\0" % len(data)).encode() + data).hexdigest() == expected, f

S = tuple(product(range(3), repeat=2))
Z = tuple(product(S, repeat=2))
X = (0, 1, 2)
Y = tuple(product((0, 1), repeat=2))
def swap(a):
    return a[::-1]
def sig(z):
    return swap(z[0]), z[1]
def pair(z):
    return swap(z[0]), swap(z[1])
def lleft(a):
    return F(a[0] - a[1], 3 + sum(a))
def lright(b):
    return F(b[1] - b[0], 4 + sum(b))
def L(z):
    return lleft(z[0]) * lright(z[1])
def K(a,b):
    return 1 + (a+1)*(b+2) + 2 * (a==b)
def raw(z):
    a,b=z
    return (2+sum(a)) * (3+b[0]*b[1]) * K(a[0],b[0]) * K(a[1],b[1])
norm = sum(map(raw,Z))
p = {z:F(raw(z), norm) for z in Z}
assert all(p[pair(z)] == p[z] and L(sig(z)) == -L(z) and L(pair(z)) == L(z) for z in Z)
def pa(p,a):
    return sum(p[a,b] for b in S)
def pb(p,b):
    return sum(p[a,b] for a in S)
q = {(a,b):pa(p,a)*pb(p,b) for a,b in Z}
assert all(q[sig(z)] == q[z] for z in Z) and q != p
def draw(z,c):
    w=lambda s:2 + z[0][s%2] + (1+s)*z[1][(s+1)%2]
    return F(w(c),sum(map(w,X)))
def ratio(z):
    return min(1,p[sig(z)]/p[z])
def flux(z,c,cnext):
    return p[z]*draw(z,c)*ratio(z)*draw(sig(z),cnext)
for z,c,cc in product(Z,X,X):
    assert flux(z,c,cc)==flux(sig(z),cc,c)
    assert sum(flux(z,c,t) for t in X)==p[z]*draw(z,c)*ratio(z)
m=sum(p[z]*abs(L(z)) for z in Z)
w = {z:p[z]*abs(L(z))/m for z in Z}
U = {z:L(z)*(p[z]-p[sig(z)])/(p[z]+p[sig(z)]) for z in Z}
tv = sum(abs(w[z]-w[sig(z)]) for z in Z)/2
absolute = sum(p[z]*abs(U[z]) for z in Z)
assert sum(p[z]*U[z] for z in Z)==sum(p[z]*L(z) for z in Z)
assert 0 < absolute == m*tv < m
assert m-absolute == sum(abs(L(z))*min(p[z],p[sig(z)]) for z in Z)

# Verify chain rule exactly as a coefficient identity in formal log primes.
@lru_cache(None)
def factors(n):
    result={}
    d=2
    while d*d <= n:
        while n%d==0:
            result[d]=result.get(d,0)+1
            n//=d
        d+=1
    if n>1:
        result[n]=result.get(n,0)+1
    return result

def logadd(expr,c,r):
    for k,power in factors(r.numerator).items():
        expr[k] += c*power
    for k,power in factors(r.denominator).items():
        expr[k] -= c*power

def normal(expr):
    return {k:c for k,c in expr.items() if c!=0}

def extend(p,z,y):
    a,b=z
    f,g=abs(lleft(a)),abs(lright(b))
    return p[z]*(f if y[0] else 1-f)*(g if y[1] else 1-g)
p_event = {y:sum(extend(p,z,y) for z in Z) for y in Y}
q_event = {y:sum(extend(q,z,y) for z in Z) for y in Y}
assert p_event[1,1]==m
lhs, chain=defaultdict(F), defaultdict(F)
for z in Z:
    logadd(lhs,p[z],p[z]/q[z])
for y in Y:
    logadd(chain,p_event[y],p_event[y]/q_event[y])
    for z in Z:
        pv,qv=extend(p,z,y),extend(q,z,y)
        if pv:
            logadd(chain,pv,(pv/p_event[y])/(qv/q_event[y]))
assert normal(lhs)==normal(chain)
wa,wb={a:pa(w,a) for a in S},{b:pb(w,b) for b in S}
r={z:extend(q,z,(1,1))/q_event[1,1] for z in Z}
ra,rb={a:pa(r,a) for a in S},{b:pb(r,b) for b in S}
target, decomp=defaultdict(F),defaultdict(F)
for a,b in Z:
    assert r[a,b]==ra[a]*rb[b]
    u=w[a,b]
    if u:
        logadd(target,u,u/r[a,b])
        logadd(decomp,u,u/(wa[a]*wb[b]))
for a in S:
    if wa[a]:
        logadd(decomp,wa[a],wa[a]/ra[a])
    if wb[a]:
        logadd(decomp,wb[a],wb[a]/rb[a])
assert normal(target)==normal(decomp)
print(f"PASS: {len(pins)} immutable blobs; {len(Z)} bank states, {len(Z)*len(X)**2} reversible Gibbs fluxes; weighted-TV and exact entropy decompositions")
