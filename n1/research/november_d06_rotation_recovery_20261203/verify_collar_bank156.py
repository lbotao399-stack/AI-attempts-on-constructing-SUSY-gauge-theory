"""Finite exact checks; no sampling of the growing, physical Wilson law."""
from fractions import Fraction as F
from itertools import permutations, product
from hashlib import sha1, blake2s
from functools import lru_cache, reduce
from pathlib import Path
from sys import argv

PIN = {
    "actual_quantitative_maxwell.md": "501831e0ab5fa1987532bb0e93731e3199a712a7",
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "center_quotient_covariant_transport.md": "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
    "replica_seam151.md": "c19ba555723f149a20d7c32ae2a0d05fbd909601",
    "patch_exchange153.md": "8e71962031e089760c9cbe64275a8aa2807d431c",
    "replica_routing152.md": "8fd60d0008fe61625f560c90957e5d18fd47f431",
    "alternating_splice154.md": "fd468f203321c90db5658cfe7b15f7c059d2ac46",
    "interface_frames154.md": "84a1c702935946765c22a5d97e2652e2f2a25a36",
    "compact_splice_rejection155.md": "98123c08c711fe527d93ec9cdc79ff00ad826621",
}
if len(argv) != 2:
    raise SystemExit("usage: verify_collar_bank156.py <exact pinned input scope>")
for fn, expected in PIN.items():
    data = (Path(argv[1]) / fn).read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == expected, fn

one = (F(1), F(0), F(0), F(0))
def mul(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
def inv(q):
    a, b, c, d = q
    return a, -b, -c, -d
def pair(qs):
    return reduce(mul, qs, one)

@lru_cache(None)
def unit(tag):
    digest = blake2s(repr(tag).encode()).digest()
    v = [F(digest[i] % 17 - 8, 11) for i in range(3)]
    n = sum(x*x for x in v)
    q = ((1-n)/(1+n), *(2*x/(1+n) for x in v))
    assert mul(q, inv(q)) == one
    return q
def step(x, i):
    return tuple(v + (j == i) for j, v in enumerate(x))
def edge(x, j, k):
    return unit(("input", x, j, k))
def tr_edge(x, j, k):
    y = step(x, j)
    if min(x[3], y[3]) >= 0 or k == 2:
        return edge(x, j, k)
    g, h = unit(("frame", x)), unit(("frame", y))
    if k == 1:
        g, h = inv(g), inv(h)
    return pair((g, edge(x, j, 1-k), inv(h)))
def plaquette(f, x, k):
    return pair((f(x, 0, k), f(step(x, 0), 1, k),
                 inv(f(step(x, 1), 0, k)), inv(f(x, 1, k))))
def value(infield, outfield, a, b):
    return (infield[a]-infield[b])*(outfield[a]-outfield[b])/2
def witness(x, y, a, b, f):
    return value([1-plaquette(f, x, k)[0] for k in range(3)],
                 [1-plaquette(f, y, k)[0] for k in range(3)], a, b)
qtests = 0
for j, k, dm, dp in product(range(3), range(3), range(1, 5), range(3)):
    inner, outer = (j, k, 0, -dm), (j, k, 0, dp)
    for a in (0, 1, 2):
        assert plaquette(tr_edge, inner, a)[0] == plaquette(edge, inner, 1-a if a < 2 else 2)[0]
        assert plaquette(tr_edge, outer, a) == plaquette(edge, outer, a)
    assert witness(inner, outer, 0, 1, tr_edge) == -witness(inner, outer, 0, 1, edge)
    assert witness(inner, outer, 1, 0, tr_edge) == witness(inner, outer, 0, 1, tr_edge)
    qtests += 1

# Three-copy permutation invariance with same selected pair across two sites.
v1, v2, v3, v4 = (2,1,4), (3,0,5), (5,2,4), (1,7,8)
def three(perm, k):
    return sum((value(v1,v2,perm[a],perm[b]) * value(v3,v4,perm[a],perm[b]))**k
               for a,b in permutations(range(3),2))/6
for k in range(1, 6):
    assert len({three(p, k) for p in permutations(range(3))}) == 1

# Exact DFT recurrence algebra parametrized by the rational positive root.
gtests = 0
for num, den in product(range(1, 12), range(2, 16)):
    if num >= den:
        continue
    z = F(num, den)
    A = z + 1/z
    c = 1/(A - 2*z)
    assert A > 2 and c > 0 and c*c*(A*A-4) == 1
    g = lambda n: c * z**abs(n)
    for n in range(-12,13):
        assert A*g(n)-g(n-1)-g(n+1) == (n == 0)
        assert g(n) > 0
        gtests += 1

# Two-bank projection can discard a hidden regressor; sign test remains valid.
p0 = {(a, b): 1+(2+a)*(2+b) for a,b in product(range(-2,3), range(3))}
Z = sum(p0.values())
p = {(a, b): F(n, Z) for (a,b),n in p0.items()}
q = {(a,b): p[-a,b] for a,b in p}
marg = lambda s, a: sum(s[a,b] for b in range(3))
overlap = sum(min(marg(p,a),marg(q,a)) for a in range(-2,3))
assert overlap >= sum(min(p[x],q[x]) for x in p)
assert overlap <= sum((p if a <= 0 else q)[a,b] for a,b in p)
print(f"PASS: {len(PIN)} immutable pins, {qtests} exact closed quaternion bank placements, "
      f"30 selected-pair relabel checks, {gtests} normal recurrence values, overlap test.")
