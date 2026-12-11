"""Exact finite algebra fixtures only; not Wilson statistics or spectral theorem."""
from fractions import Fraction as Q
from pathlib import Path
import hashlib, sys

scope = Path(sys.argv[1])
pins = {
    "pf_star151.md": "a5b439eed4d333f04b443cf172765492fcc8580f",
    "pf_star_review151.md": "699cb42b573d79208090515f07bf5cf2d74a4588",
    "sparse_decimation152.md": "849bc703174446bfea8e008885dc37401b0a2650",
    "sparse_decimation_review152.md": "0e503f84528773835b3fc028dcc8c21ea35e495a",
}
for path, sha in pins.items():
    b=(scope/path).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==sha
n=48
def dist(i,j): return min((i-j)%n,(j-i)%n)
patches=[(1,2),(13,14),(25,26),(37,38)]
def pd(i,S): return min(dist(i,j) for j in S)

# Real symmetric cyclic nearest-neighbor fixture, with alternating diagonal
# signs and independent rational edits; the wrapping hop is antiperiodic.
def mat(changed):
    H=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        H[i][i]=Q(3 if i%2==0 else -3)
        j=(i+1)%n
        w=Q(-1,10) if j==0 else Q(1,10)
        if (i,j) in changed: w=Q(7,10)
        H[i][j]=H[j][i]=w
    return H

def product(A,B):
    return [[sum((A[i][k]*B[k][j] for k in range(n) if A[i][k] and B[k][j]),Q(0)) for j in range(n)] for i in range(n)]

def floor_works(H,g):
    # Positive H²-g² via symmetric strict diagonal dominance.
    M=product(H,H)
    return all(M[i][i]-g*g>sum(abs(M[i][j]) for j in range(n) if j!=i) for i in range(n))

Hs=[mat([])]+[mat([p]) for p in patches]
H=mat(patches)
g=Q(2)
assert all(floor_works(M,g) for M in Hs)

# Stereographic rational circle replaces trig solely for exact finite fixture.
# t=1 at each patch endpoint; t=0 beyond radius 4.
chi=[[Q(0) for _ in range(n)] for _ in range(len(patches)+1)]
for x in range(n):
    active=[i for i,S in enumerate(patches) if pd(x,S)<4]
    assert len(active)<=1
    if not active:
        chi[0][x]=1
    else:
        i=active[0]
        t=Q(4-pd(x,patches[i]),4)
        chi[i+1][x]=2*t/(1+t*t)
        chi[0][x]=(1-t*t)/(1+t*t)
    assert sum(c[x]**2 for c in chi)==1
for i,c in enumerate(chi):
    assert all(H[x][y]*c[y]==Hs[i][x][y]*c[y] for x in range(n) for y in range(n))
delta2=max(sum((c[x]-c[(x+1)%n])**2 for c in chi) for x in range(n))
# Cauchy-Schwarz counting has maximum 2 neighbours and row/column degree 2.
eps2=4*Q(7,10)**2*delta2
assert eps2<g*g
# Exact quadratic form of stacked commutators; dominates by epsilon².
B=[[Q(0) for _ in range(n)] for _ in range(n)]
for c in chi:
    C=[[H[x][y]*(c[y]-c[x]) for y in range(n)] for x in range(n)]
    Ct=list(map(list,zip(*C))); CC=product(Ct,C)
    B=[[B[x][y]+CC[x][y] for y in range(n)] for x in range(n)]
assert all(B[x][x]+sum(abs(B[x][y]) for y in range(n) if y!=x)<=eps2 for x in range(n))
for step in range(1,11):
    v=[Q(((x+3)*step)%11-5,step) for x in range(n)]
    sq0=sum(x*x for x in v)
    assert sum((c[x]*v[x])**2 for c in chi for x in range(n))==sq0
    actual=[sum(H[x][y]*v[y] for y in range(n)) for x in range(n)]
    for i,c in enumerate(chi):
        loc=[sum(Hs[i][x][y]*c[y]*v[y] for y in range(n)) for x in range(n)]
        comm=[sum(H[x][y]*(c[y]-c[x])*v[y] for y in range(n)) for x in range(n)]
        assert loc==[c[x]*actual[x]+comm[x] for x in range(n)]
assert floor_works(H,Q(2)) # independent full finite check, not used analytically

# Contract patches, exhaust all pairs and confirm quotient-distance inequality.
rho=[[dist(i,j) for j in range(n)] for i in range(n)]
for S in patches:
    for i in S:
        for j in S: rho[i][j]=0
for k in range(n):
    for i in range(n):
        for j in range(n):
            rho[i][j]=min(rho[i][j],rho[i][k]+rho[k][j])
L=min(dist(i,j) for p,S in enumerate(patches) for T in patches[p+1:] for i in S for j in T)
D=max(dist(i,j) for S in patches for i in S for j in S)
assert all((dist(i,j)-D)*L<=rho[i][j]*(L+D) for i in range(n) for j in range(n))

# Lattice-packing sum: pairwise finite exact geometric weights, no factor n.
# Any subset of the full roster has smaller tail than all lattice sites.
q=Q(1,4)
for S in patches:
    A=[]
    for T in patches:
        if T==S: continue
        qdist=min(rho[e][f] for e in S for f in T)
        A.append(sum(q**(dist(e,f)) for e in S for f in T)*Q(2)**qdist)
    tail=sum(Q(1,2)**dist(e,f) for e in S for f in range(n) if dist(e,f)>=L)
    assert sum(A)<=tail
print("4 pinned source hashes; 48-site antiperiodic rational 4-patch fixture; exact partition/gluing/commutator, 10 vectors; 2304 quotient pairs and 4 weighted row tails passed")
