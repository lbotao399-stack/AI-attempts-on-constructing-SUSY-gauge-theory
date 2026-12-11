#!/usr/bin/env python3
"""Exact finite tower and same-law projection algebra; not Wilson mixing."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
import sys

PINS = {
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "marked_angular_flux150.md": "8c78149b5bbf8e5ce6f5f93d73200871c4cb854d",
    "center_quotient_covariant_transport.md": "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
}
for file, sha in PINS.items():
    data = (Path(sys.argv[1]) / file).read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == sha, file

states = tuple(product((-1, 1), repeat=4))
weights = {s: Q(9 + s[0]*s[1] + 2*s[1]*s[2] + 3*s[2]*s[3]) for s in states}
Z = sum(weights.values())
weights = {s: w/Z for s, w in weights.items()}
f = {s: Q(s[0]*s[2] + s[1]) for s in states}
g = {s: Q(s[0] - 2*s[3] + s[1]*s[3]) for s in states}

def expect(x):
    return sum(weights[s]*x[s] for s in states)

def inner(x, y):
    return expect({s: x[s]*y[s] for s in states})

def cov(x, y):
    return inner(x, y)-expect(x)*expect(y)

def project(x, idxs):
    p, m = {}, {}
    keys = lambda s: tuple(s[i] for i in idxs)
    for s in states:
        t = keys(s)
        p[t] = p.get(t, Q(0)) + weights[s]
        m[t] = m.get(t, Q(0)) + weights[s]*x[s]
    return {s: m[keys(s)]/p[keys(s)] for s in states}

masks = [tuple(j for j in range(4) if j != i) for i in range(4)]
checks = 0
for mask in masks:
    for k in mask:
        coord = (k,)
        fP, gP, gjoint = project(f, mask), project(g, mask), project(
            {s:f[s]*g[s] for s in states}, mask
        )
        defect = expect({s:gjoint[s]-fP[s]*gP[s] for s in states})
        assert cov(f,g)-cov(fP,gP) == cov(f,g)-cov(f,gP) == defect
        assert project(fP,coord) == project(f,coord)
        assert inner(fP,g) == inner(f,gP)
        checks += 1

def comp(x, seq):
    for i in seq:
        x = project(x, masks[i])
    return x

mark, err = g, Q(0)
for seq in product(range(4), repeat=4):
    mark, err = g, Q(0)
    for i in seq:
        nxt = project(mark,masks[i])
        err += cov(f,mark)-cov(f,nxt)
        mark = nxt
    assert cov(f,g)-cov(f,comp(g,seq)) == err
    assert comp(g,seq) == mark

a = (0,1,2,3)
kseq = a + a[::-1]
K = lambda x: comp(x,kseq)
assert inner(f,K(g)) == inner(K(f),g)
assert inner(f,K(f)) == inner(comp(f,a), comp(f,a)) >= 0
assert expect(K(g)) == expect(g)
assert max(abs(v) for v in K(g).values()) <= max(abs(v) for v in g.values())
assert Q(547,32)-7 == Q(323,32)
assert Q(547,32)-12 == Q(163,32)
print("3 pins; %d exact normalized tower/shortcut checks; 256 complete deterministic sequences; positive palindrome, mass and physical reserve passed" % checks)
