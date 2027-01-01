"""Test the continuation identities on a periodic two-direction SU(2) slice."""
from itertools import product
from math import sqrt, cos, sin, atan2, dist, exp
from random import Random

rng = Random(1184)
one = (1., 0., 0., 0.)
d0 = .006
side = 6
L = 3
sites = list(product(range(side), repeat=2))
edges = list(product(sites, range(2)))


def mul(q, p):
    a, b, c, d = q
    w, x, y, z = p
    return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y+c*w+d*x-b*z, a*z+d*w+b*y-c*x)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def sample(scale=1.):
    v = [rng.gauss(0, 1) for _ in range(3)]
    t = rng.uniform(-scale, scale)
    a = sin(t)/sqrt(sum(x*x for x in v))
    return (cos(t), *(a*x for x in v))


def nex(x, d, a=1):
    return tuple((y+a*(i == d)) % side for i, y in enumerate(x))


def root(x):
    return tuple(y-y % L for y in x)


def frame(U):
    f = {}
    for x in sites:
        p = root(x)
        q = one
        for d in (1, 0):
            while p[d] != x[d]:
                q = mul(q, U[p, d])
                p = nex(p, d)
        f[x] = q
    return f


def act(h, U):
    return {(x, k): mul(mul(h[x], u), inv(h[nex(x, k)]))
            for (x, k), u in U.items()}


def undo(h):
    return {x: inv(h[x]) for x in sites}


def clip(v, replica):
    p = mul(v, inv(replica))
    r = dist(p, one)/d0
    if r <= 1:
        return v
    if r >= 2:
        return replica
    a = exp(-1/(4-r*r))
    chi = a/(a+exp(-1/(r*r-1)))
    vnorm = dist(p[1:], (0, 0, 0))
    t = chi*atan2(vnorm, p[0])
    return mul((cos(t), *(sin(t)*x/vnorm for x in p[1:])), replica)


def clipped(U):
    return {e: clip(v, replica[e]) for e, v in act(frame(U), U).items()}


def face(U, x):
    return mul(mul(U[x, 0], U[nex(x, 0), 1]),
               inv(mul(U[x, 1], U[nex(x, 1), 0])))


def straight(U, x, k):
    q = one
    for _ in range(L):
        q = mul(q, U[x, k])
        x = nex(x, k)
    return q


large = unassigned = nontree = changed = 0
for i in range(72):
    coarseg = {x: sample() for x in sites if x == root(x)}
    replica = {(x, k): mul(inv(coarseg[root(x)]), coarseg[root(nex(x, k))])
               for x, k in edges}
    h = {x: sample() if root(x) != x else one for x in sites}
    V = act(h, {e: mul(u, sample(1.8*d0)) for e, u in replica.items()})
    if i % 2:
        V[(4, 4), 0] = sample(2.)
    # 0 is a tree edge, 1 at (1,0) is not. All other values are unassigned.
    E = ((0, 0), 0) if i % 3 else ((1, 0), 1)
    B = {E}
    star = {e: sample() for e in edges}
    A = {e: star[e] if e in B else V[e] for e in edges}
    g, u = frame(V), frame(A)
    rel = {x: mul(inv(g[x]), u[x]) for x in sites}
    col = act(undo(g), clipped(V))
    vf = act(undo(u), clipped(A))
    F = act(rel, vf)
    direct = act(undo(g), clipped(A))
    for e in edges:
        assert dist(F[e], direct[e]) < 1.e-12
        assert dist(F[e], col[e]) <= 4*d0+1.e-12
        large += dist(vf[e], col[e]) > 4*d0
        unassigned += e not in B and dist(A[e], vf[e]) > .1
    for x in sites:
        assert dist(face(F, x), one) <= 8*d0+1.e-12
        if x == root(x):
            assert dist(rel[x], one) < 1.e-12
            for k in range(2):
                assert dist(straight(F, x, k), straight(replica, x, k)) <= 2*L*d0+1.e-12
    touched = max(dist(v, one) for v in rel.values()) > 1.e-10
    if i % 3:
        changed += touched
    else:
        assert not touched
        nontree += dist(col[E], F[E]) > 1.e-10
    # Arbitrary instruction values outside B must not enter the continued clips.
    other = {e: sample() if e not in B else star[e] for e in edges}
    A2 = {e: other[e] if e in B else V[e] for e in edges}
    assert A2 == A and clipped(A2) == clipped(A)
assert large and unassigned and nontree and changed
print(f"Passed 72 SU(2) continuations, {large} failures without alignment, "
      f"{nontree} column changes with unchanged tree and {changed} tree changes")
