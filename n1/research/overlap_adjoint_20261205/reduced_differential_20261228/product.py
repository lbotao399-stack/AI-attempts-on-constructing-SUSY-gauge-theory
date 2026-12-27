"""Small ordinary-jet check of the free identities used in Product.md."""
from collections import defaultdict
from itertools import permutations
from math import comb


def add(*args):
    d = defaultdict(int)
    for v in args:
        for k, a in v.items():
            d[k] += a
    return {k: a for k, a in d.items() if a}


def scale(a, x):
    return {k: a*v for k, v in x.items() if a*v}


def var(k):
    # k = (0 for c or 1 for b, d1, d2, color).
    return {} if k[0] == 0 and k[1]+k[2] == 0 else {(k,): 1}


def prod(a, b):
    p = defaultdict(int)
    for v, x in a.items():
        for w, y in b.items():
            c = tuple(t for t in v+w if not t[0])
            if len(set(c)) == len(c):
                swaps = sum(i > j for k, j in enumerate(c) for i in c[:k])
                p[tuple(sorted(v+w))] += x*y*(-1)**swaps
    return add(p)


def derive(v, f, odd=False):
    terms = []
    for w, x in v.items():
        s = x
        for i, k in enumerate(w):
            terms.append(prod(prod({w[:i]: s}, f(k)), {w[i+1:]: 1}))
            if odd and k[0] == 0:
                s = -s
    return add(*terms)


def step(k, i):
    e, a, b, u = k
    return var((e, a+(i == 1), b+(i == 2), u))


def split(k):
    e, a, b, u = k
    x, y = (u+1) % 3, (u+2) % 3
    terms = []
    for i in range(a+1):
        for j in range(b+1):
            f = comb(a, i)*comb(b, j)
            for p, q, sign in ((x, y, 1), (y, x, -1)):
                terms.append(scale(sign*f, prod(var((0, i, j, p)), var((e, a-i, b-j, q)))))
    s = add(*terms)
    if not e:
        assert all(n % 2 == 0 for n in s.values())
        s = {m: n//2 for m, n in s.items()}
    return s


def delta(v):
    return derive(v, split, True)


def p(v, i=1):
    return derive(v, lambda k: step(k, i))


def dot(a, b):
    return add(*(prod(u, v) for u, v in zip(a, b, strict=True)))


def triple(a):
    return add(*(scale(1 if (j-i) % 3 == 1 else -1, prod(prod(a[i], a[j]), a[k]))
                 for i, j, k in permutations(range(3))))


def dot_spin(k):
    e, a, b, u = k
    return scale(b, var((e, a+1, max(0, b-1), u)))


def check():
    x = [var((0, 1, 0, u)) for u in range(3)]
    y = [var((0, 0, 1, u)) for u in range(3)]
    b = [var((1, 0, 0, u)) for u in range(3)]
    S, J, Z, X = dot(x, y), dot(x, b), dot(x, list(map(p, x))), triple(x)
    B = dot(b, b)
    C = add(dot(x, [p(t, 2) for t in b]), scale(-1, dot(y, [p(t) for t in b])))
    Y = prod(p(S), X)
    W = scale(-1, prod(p(S), Z))
    assert J and X and not prod(J, X)
    assert B and C and not delta(B) and not delta(S) and not delta(J)
    assert not delta(X) and delta(Z) == scale(-1, X)
    assert Y and len(Y) == 3 and {abs(a) for a in Y.values()} == {6}
    assert delta(W) == Y and not delta(Y)
    for v in (W, Y):
        assert not derive(v, dot_spin)
        assert all(sum(k[1]-k[2] for k in w) == 4 for w in v)
    # Divide the B-shell by its common constant and use g=z_1.
    def A(k):
        e, a, d, u = k
        return {} if e or not a else scale(a, var((1, a-1, d, u)))
    assert derive(S, A, True) == dot(y, b)
    assert p(S, 2) and not delta(p(S, 2))
    print("J X=0, Y=(p S) X terms", len(Y), "W terms", len(W))
    print("Free differential, highest weights and linear B-shell PASS")


if __name__ == "__main__":
    check()
