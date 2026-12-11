"""Exact finite rational fixture, not a Wilson/continuum proof."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import permutations, product
from math import factorial
from pathlib import Path
from sys import argv

PINS = {
    "replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601",
    "replica_routing152.md":"8fd60d0008fe61625f560c90957e5d18fd47f431",
    "patch_exchange153.md":"8e71962031e089760c9cbe64275a8aa2807d431c",
    "alternating_splice154.md":"fd468f203321c90db5658cfe7b15f7c059d2ac46",
    "integrated_collar_information156.md":"e226e1843a6d4d98f0a12dd7861abc4a9f89135a",
    "smeared_transmission152.md":"6477cbb79e9d750b019c049837e52a179d270468",
    "weighted_attenuation_scope_review152.md":"6421df867bba210e6d02da5e4b10fc982fcb2be2",
    "odd_pressure_transport153.md":"66cf30e2b90a9f0f877fa3d331289f781f9d8d7a",
}
if len(argv) < 2:
    raise SystemExit("pass one or more exact pinned data paths")
for f,sha in PINS.items():
    paths = [Path(d)/f for d in argv[1:] if (Path(d)/f).is_file()]
    assert paths
    assert any(sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==sha
               for b in (p.read_bytes() for p in paths)), f

def prod(xs):
    y=F(1)
    for x in xs:
        y *= x
    return y
def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def dp(mat, signed=True):
    n=len(mat)
    return sum((sign(p) if signed else 1)*prod(mat[i][p[i]] for i in range(n))
               for p in permutations(range(n)))

def fixture(n, eps, lam, orthogonal=False):
    # A=(s,x), B=(t,y).  x/y sign interactions always present.
    # In the nonorthogonal case also align positive label states s,t.
    X = list(product(range(n),(-1,1)))
    size=len(X)
    uv=[[((1-lam)/n + lam*(j==s)) for j in range(n)] for s,x in X]
    f=[[1+eps*x*y + (0 if orthogonal else eps*(n*(s==t)-1)/2)
        for t,y in X] for s,x in X]
    assert min(min(row) for row in f)>0
    assert all(sum(row)==size for row in f)
    assert all(sum(row)==size for row in zip(*f))
    Q=F(1,size**2)
    P=[[sum(Q * f[a][b]*uv[a][i]*uv[b][j] for a,b in product(range(size),repeat=2))
        for j in range(n)] for i in range(n)]
    assert all(sum(row)==F(1,n) for row in P)
    assert all(sum(row)==F(1,n) for row in zip(*P))
    Z=factorial(n)*dp(P,False); H=factorial(n)*dp(P)
    assert Z>=factorial(n)*F(1,2*n**3)**n
    if n==2:
        c=sum(Q*f[a][b]*(uv[a][0]-uv[a][1])*(uv[b][0]-uv[b][1])
              for a,b in product(range(size),repeat=2))
        assert Z==(1+c*c)/4 and H/Z==2*c/(1+c*c)
    AA=list(product(range(size),repeat=n))
    perms={a:dp([uv[x] for x in a],False) for a in AA}
    dets={a:dp([uv[x] for x in a]) for a in AA}
    Z0=H0=R_weight=R_orbit=weighted_square=F(0)
    Qpow=Q**n
    for a,b in product(AA,repeat=2):
        g=prod(f[x][y] for x,y in zip(a,b))
        gs=prod([f[a[0]][b[1]], f[a[1]][b[0]],*(f[a[j]][b[j]] for j in range(2,n))])
        V=perms[a]*perms[b]; W=dets[a]*dets[b]
        assert abs(W)<=V
        Z0 += V*g
        H0 += W*g
        R_weight += abs(W)*abs(g-gs)/2
        R_orbit += abs(W)*g*abs(g-gs)/(g+gs)
        weighted_square += W*W
    for s1,s2,t1,t2 in product(range(size),repeat=4):
        assert (
            f[s1][t1]*f[s2][t2] - f[s1][t2]*f[s2][t1]
            ==
            (f[s1][t1]+f[s2][t2]-f[s1][t2]-f[s2][t1])
            +(f[s1][t1]-1)*(f[s2][t2]-1)-(f[s1][t2]-1)*(f[s2][t1]-1)
        )
    assert Qpow*Z0==Z and Qpow*H0==H
    assert R_weight==R_orbit and R_weight>=abs(H0)
    d2=Q*sum((x-1)**2 for row in f for x in row)
    # Exact HS moment for TT*, centered kernel h = f-1, as an A->A matrix.
    tt2=Q*sum((sum((f[a][b]-1)*(f[c][b]-1)/size for b in range(size)))**2
              for a,c in product(range(size),repeat=2))
    Dnorm=Q**2*sum((f[a][b]*f[c][d]-f[a][d]*f[c][b])**2
                   for a,b,c,d in product(range(size),repeat=4))
    assert Dnorm==4*d2+2*(d2*d2-tt2)
    gram=[[sum(uv[a][i]*uv[a][j] for a in range(size))/size for j in range(n)]
          for i in range(n)]
    assert weighted_square*Qpow==factorial(n)**2*dp(gram)**2
    # Check (4) after squaring, avoiding any floating point.
    assert 4*(Qpow*R_weight)**2 <= weighted_square*Qpow*Dnorm*(1+d2)**(n-2)
    if orthogonal:
        assert H==0 and R_weight>0
    return len(AA)**2

count=0
for n, e, lam, orth in product([2,3], [F(1,5),F(2,7)], [F(1,4),F(2,3)], [False,True]):
    count += fixture(n,e,lam,orth)
print(f"PASS {len(PINS)} source pins; 16 positive balanced 2/3-path tables, {count} exact oriented states, signed vs absolute separation, Gram/double wedge HS identities")
