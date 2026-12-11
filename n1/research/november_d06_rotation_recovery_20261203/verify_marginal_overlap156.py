"""Residue/geometry and exact normalized finite overlap checks, not an analytic proof.

Invocation: python3 -I -B verify_marginal_overlap156.py <source-scope> [<source-scope> ...]
The optional extra scope permits the R155 packet and older input pins to be stored separately.
"""
from fractions import Fraction
from functools import reduce
from hashlib import sha1
from itertools import product
from pathlib import Path
import sys

pins = {
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "center_quotient_covariant_transport.md": "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
    "replica_seam151.md": "c19ba555723f149a20d7c32ae2a0d05fbd909601",
    "interface_frames154.md": "84a1c702935946765c22a5d97e2652e2f2a25a36",
    "alternating_splice154.md": "fd468f203321c90db5658cfe7b15f7c059d2ac46",
    "patch_exchange153.md": "8e71962031e089760c9cbe64275a8aa2807d431c",
    "compact_splice_rejection155.md": "98123c08c711fe527d93ec9cdc79ff00ad826621",
    "splice_review155.md": "08b6f55f143e8b2d545ef4976822189429595e6a",
    "pivot_alignment155.md": "09dc27dfc10a8a04e1b770835bc99c3b50d36dd2",
}
scopes = list(map(Path, sys.argv[1:])) or [Path(__file__).parent]
for file_name, control in pins.items():
    blob = next((d / file_name for d in scopes if (d / file_name).is_file()), None)
    assert blob is not None, file_name
    data = blob.read_bytes()
    assert sha1(("blob %d\0" % len(data)).encode() + data).hexdigest() == control, file_name

def step(x, i, s=1):
    return tuple(a + (s if k == i else 0) for k, a in enumerate(x))

def plaque(x, i, k):
    return {(x, i), (step(x, i), k), (step(x, k), i), (x, k)}

def vertices(x, i, k):
    return {x, step(x, i), step(x,k), step(step(x,i),k)}

def star(edge):
    x, i = edge
    return tuple(plaque(y, i, k) for k in range(4) if k != i for y in (x, step(x,k,-1)))

def switched(edge):
    x, i = edge
    return min(x[0], step(x,i)[0]) < 0

def translate(edge):
    x, i = edge
    return step(x,0,-1), i

sheet_sq = 0
for q in range(4, 23):
    for j0 in range(-5, 5):
        squares = [(0, a, b, j0) for a, b in product(range(1, q - 1, 2), repeat=2)]
        seen = set()
        for x in squares:
            sites = vertices(x,1,2)
            assert not (sites & seen)
            seen |= sites
            sheet_sq += 1
            for outer in plaque(x,1,2):
                assert not switched(outer)
                w = translate(outer)
                w_star = star(w)
                assert all(switched(e) for p in w_star[1:] for e in p)
                assert {e for e in w_star[0] if not switched(e)} == {outer}
                neighbor = set.union(*w_star)
                assert len(neighbor) <= 19
                assert all(abs(w[0][3] - f[0][3]) <= 1 for f in neighbor)
                # With j-residue of w equal to (o+2) or (o+3) the entire star
                # avoids one class o; with +3 it avoids classes {o,o+1}.
                assert all(f[0][3]%5 != (j0-2)%5 for f in neighbor)
                assert all(f[0][3]%5 not in {(j0-3)%5,(j0-2)%5} for f in neighbor)
        assert len(squares) == ((q-1)//2)**2

# Noncommutative exact Q8 check of pullback supports and identical interior staples.
Q = tuple(product((1, -1), range(4)))
ONE = (1, 0)
def mul(q,r):
    s,a=q
    t,b=r
    if a==0 or b==0:
        return s*t, a+b
    if a==b:
        return -s*t,0
    if (a,b) in ((1,2),(2,3),(3,1)):
        return s*t,6-a-b
    return -s*t,6-a-b

def inv(q):
    return q if q[1]==0 else (-q[0],q[1])

def qprod(qs):
    return reduce(mul, qs, ONE)

def initial(rep, x, i):
    a = sha1(repr((rep,x,i)).encode(), usedforsecurity=False).digest()[0]
    return Q[a % len(Q)]

def seed(x):
    y = (0, x[1], x[2], x[3])
    return mul(initial(0,y,1), inv(initial(1,y,2)))

def hybrid(field, rep, x, i):
    if not switched((x,i)):
        return field(rep,x,i)
    hx, hy = seed(x), seed(step(x,i))
    if rep:
        hx,hy=inv(hx),inv(hy)
    return qprod((hx,field(1-rep,x,i),inv(hy)))

def once(rep, x, i):
    return hybrid(initial,rep,x,i)

def edge(field, k, x, a, s):
    return field(k,x,a) if s==1 else inv(field(k,step(x,a,-1),a))

def staple(field,k,x,i,j,s):
    y=step(x,i)
    return qprod((edge(field,k,x,j,s),field(k,step(x,j,s),i),
                  edge(field,k,step(y,j,s),j,-s)))

nstar = 0
for j0, i, r, t, rep in product(range(-4,5),(1,2),range(-2,3),range(-2,3),(0,1)):
    x=(-1,r,t,j0)
    y=step(x,i)
    assert hybrid(once,rep,x,i)==initial(rep,x,i)
    gx,gy=(seed(x),seed(y)) if rep==1 else (inv(seed(x)),inv(seed(y)))
    for j,s in product(range(4),(-1,1)):
        if j==i:
            continue
        orig=staple(initial,rep,x,i,j,s)
        moved=qprod((inv(gx),staple(once,1-rep,x,i,j,s),gy))
        if (j,s)!=(0,1):
            assert moved==orig
        else:
            X,Y=step(x,0),step(y,0)
            hx,hy=(seed(X),seed(Y)) if rep==0 else (inv(seed(X)),inv(seed(Y)))
            e_star=qprod((hx,initial(1-rep,X,i),inv(hy)))
            assert moved==qprod((initial(rep,x,0),e_star,inv(initial(rep,y,0))))
        nstar += 1

# Coupled finite positive densities: exact conservation of the coarse marginal
# even after a held-dependent correction and exact attainment by perfect
# conditional resampling. Both laws have unequal unnormalized totals.
hidden=list(product(Q, repeat=2))
ZS=range(7)
def trace(q):
    return q[0] if q[1]==0 else 0

def raw_p(z,c):
    x,y=c
    return 5 + z%2 + (z%3+1)*trace(mul(x,y)) + trace(x)

def raw_q(z,c):
    x,y=c
    return 8 + (2*z+1)%5 + (z%4+1)*trace(mul(y,mul(Q[z%8],x))) - trace(y)

def normalize(score):
    t=sum(score(z,c) for z,c in product(ZS,hidden))
    assert min(score(z,c) for z,c in product(ZS,hidden)) > 0
    return {(z,c):Fraction(score(z,c),t) for z,c in product(ZS,hidden)},t

p,d1=normalize(raw_p); q,d2=normalize(raw_q)
assert d1 != d2
def perm(z,c):
    x,y=c
    return (mul(Q[z%8],x), y) if z%2==0 else (x,mul(y,Q[z%8]))

for z in ZS:
    assert len({perm(z,c) for c in hidden})==len(hidden)
pc={z:sum(p[z,c] for c in hidden) for z in ZS}
qc={z:sum(q[z,c] for c in hidden) for z in ZS}
q_fine={(z,c):q[z,perm(z,c)] for z,c in product(ZS,hidden)}
q_ideal={(z,c):qc[z]*p[z,c]/pc[z] for z,c in product(ZS,hidden)}
cap=sum(min(pc[z],qc[z]) for z in ZS)
assert 0 < cap < 1
assert all(sum(q_fine[z,c] for c in hidden)==qc[z] for z in ZS)
assert all(sum(q_ideal[z,c] for c in hidden)==qc[z] for z in ZS)
assert sum(min(p[zc],q_fine[zc]) for zc in p) < cap
assert sum(min(p[zc],q_ideal[zc]) for zc in p) == cap
assert sum(Fraction((z+c[0][1])%5,4)*min(p[z,c],q_fine[z,c])
           for z,c in p) <= cap
print(f"PASS: {len(pins)} immutable blobs, {sheet_sq} disjoint lattice witness squares, "
      f"{nstar} exact Q8 pulled-back staples, {len(p)} rational normalized paired states")
