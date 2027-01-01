"""Two-stress Ward compatibility under the proper signed permutation group."""
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ward_pairs import axes, pairs, multisets, combine, divide, tensor_column


def orbit(key, source):
    a, b, m = key
    indices = (a if source else (a,))+b+m
    parity = indices.count(0) % 2
    if any(indices.count(i) % 2 != parity for i in axes):
        return {}
    out = {}
    for p in permutations(axes):
        sign = (-1)**sum(p[i] > p[j] for i, j in pairs)

        def transform(block):
            return tuple(sorted(p[j] for j in block))

        left = (tuple(sorted((transform(a), transform(b)))) if source
                else (p[a], transform(b)))
        new = left+(transform(m),)
        out[new] = out.get(new, 0)+sign**parity
    return {k: v for k, v in out.items() if v}


def invariant_basis(r, source):
    labels = multisets(pairs, 2) if source else product(axes, pairs)
    order = r-1 if source else r
    for a, b in labels:
        for m in multisets(axes, order):
            v = orbit((a, b, m), source)
            if v and min(v) == (a, b, m):
                yield v


def divergence(u):
    v = {}
    for k, val in u.items():
        v = combine(v, tensor_column(k), val)
    return v


def double(b):
    """Antisymmetric part of z_rho b_{nu,rho sigma}."""
    out = {}
    for (nu, pair, m), val in b.items():
        for rho, sigma in {pair, pair[::-1]}:
            if sigma == nu:
                continue
            key = tuple(sorted((nu, sigma))), tuple(sorted(m+(rho,)))
            out[key] = out.get(key, 0)+(1 if sigma > nu else -1)*val
    return {k: v for k, v in out.items() if v}


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v and max(v) in pivots:
            v = combine(v, pivots[max(v)], -v[max(v)])
        if v:
            pivots[max(v)] = divide(v, v[max(v)])
    return len(pivots)


def check():
    for r, counts in [(1, (3, 3, 0, 3)), (3, (9, 10, 2, 8)),
                      (5, (28, 26, 4, 22))]:
        inputs = list(invariant_basis(r, True))
        targets = list(invariant_basis(r, False))
        images = list(map(divergence, inputs))
        assert all(not double(b) for b in images)
        assert rank(targets+images) == len(targets)
        out = len(inputs), len(targets), rank(map(double, targets)), rank(images)
        assert out == counts and out[1] == out[2]+out[3]
        print("signed axes, degree", r, out)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
