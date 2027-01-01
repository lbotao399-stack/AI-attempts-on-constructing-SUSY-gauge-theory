"""Spin multiplicities and returning two equations through a common transfer."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

rng = Random(1036)
pairs = list(combinations(range(4), 2))


def sign(p):
    return (-1)**sum(u > v for i, u in enumerate(p) for v in p[i+1:])


n = 0
sums = [0]*7
for p in permutations(range(4)):
    for s in product((-1, 1), repeat=4):
        if sign(p)*s[0]*s[1]*s[2]*s[3] != 1:
            continue
        n += 1
        v = sum(s[i] for i in range(4) if p[i] == i)
        f = star = 0
        for i, j in pairs:
            a, b = p[i], p[j]
            u = s[i]*s[j]
            if {i, j} == {a, b}:
                f += u*(1 if a < b else -1)
            if len({i, j, a, b}) == 4:
                star += u*sign([a, b, i, j])
        A, B = 1+Q(f+star, 2), 1+Q(f-star, 2)
        assert A*B == v*v
        for i, term in enumerate((v*f, v*v*f, v*v*(f-1), A*(A-2), A*(B-1), v*v*(A-1), v*v*(B-1))):
            sums[i] += term
assert n == 192 and sums == [0, 2*n, n, 0, 0, n, n]


def add(x, y, c=1):
    return [u+c*v for u, v in zip(x, y)]


def action(a, x, inv=False):
    j, k, factor = a
    out = [v*(3 if inv else Q(1, 3)) for v in x]
    out[j] += (-1 if inv else 1)*out[k]*factor
    return out


def forward(w, history):
    for a in reversed(history):
        w = action(a, w)
    return w


def backward(w, history):
    for a in history:
        w = action(a, w, True)
    return w


def propagate(history, initial):
    n = len(history)
    z = [[Q(rng.randint(-2, 2), 81**(n-s)) for j in range(5)] for s in range(n)]
    c = [None]*n + [initial]
    for i in reversed(range(n)):
        c[i] = add(action(history[i], c[i+1]), z[i])
    w = backward(c[0], history)
    should = list(initial)
    for i in range(n):
        should = add(should, backward(z[i], history[i:]))
    assert w == should
    # All residuals, including their sign and the s=0 endpoint.
    correction = [0]*5
    for s in range(n+1):
        assert add(c[s], forward(w, history[s:]), -1) == correction
        if s < n:
            correction = action(history[s], add(correction, z[s], -1), True)
    return w, c[0]


bad = 0
for trial in range(50):
    history = [(*rng.sample(range(5), 2), Q(rng.randint(-5, 5), 243))
               for i in range(3+trial % 7)]
    collar = Q(trial+1, 1400)
    u, m = propagate(history, [0, 0, 1, 0, 1])
    v, t = propagate(history, [0, 0, 0, 0, 1+collar])
    bad += backward(m, history[::-1]) != u
    w = [v[-1]*a-u[-1]*b for a, b in zip(u, v)]
    assert not w[-1] and w[2]-w[0] > Q(1, 2)
    assert forward(w, history) == [v[-1]*a-u[-1]*b for a, b in zip(m, t)]
assert bad >= 40
print(f"Currents: {n} rotations, 100 equation histories, {bad}/50 reversed orders detected")
