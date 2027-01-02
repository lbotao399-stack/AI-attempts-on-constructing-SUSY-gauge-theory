"""Exact SU(3) jet ranks for all five AP shapes. Requires SymPy."""
from itertools import combinations, combinations_with_replacement, permutations, product
import sympy as s

D = tuple(range(4))
planes = list(combinations(D, 2))
jets = list(product(D, planes))
I = s.I
sigma = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -I], [I, 0]]), s.diag(1, -1)]
gamma = [s.kronecker_product(sigma[1], x) for x in sigma]
gamma.append(s.kronecker_product(sigma[0], s.eye(2)))
chi = s.diag(1, 1, -1, -1)
C = -s.kronecker_product(s.eye(2), I*sigma[1]) * chi
assert s.prod(gamma) == chi


def tensor(blade, sign):
    a = s.prod([gamma[j] for j in blade], start=s.eye(4))
    f = C*a
    assert f.T == sign*f
    # sign + for f (symmetric slots), - for d (exterior slots).
    triples = combinations_with_replacement if sign == 1 else combinations
    vec, forbidden = [], []
    for out in D:
        for u, v, w in triples(D, 3):
            vec.append(f[u, v]*a[out, w]+sign*f[u, w]*a[out, v]+f[v, w]*a[out, u])
            if sum(chi[i, i] for i in (out, u, v, w)) % 6:
                forbidden.append(len(vec)-1)
    return s.Matrix(vec), forbidden


def orbit(reps, action):
    unseen = set(reps)
    while unseen:
        x = min(unseen)
        group = sorted({p(x) for p in action})
        yield group
        unseen.difference_update(group)


def cubics(acts, sign):
    lengths = (1, 2) if sign == 1 else (0, 3, 4)
    blades = [b for k in lengths for b in combinations(D, k)]
    tensors = {}
    for b in blades:
        tensors[b], bad = tensor(b, sign)
    groups = list(orbit(blades, acts))
    vectors = s.Matrix.hstack(*(sum((tensors[b] for b in g), s.zeros(len(tensors[g[0]]), 1))
                                for g in groups))
    wrong = vectors.extract(bad, list(range(vectors.cols)))
    allowed = vectors.rank() - wrong.rank()
    pivots = []
    if sign == 1:
        labels = [i for i, g in enumerate(groups) if len(g[0]) == 1]
        v = vectors[:, labels]
        assert not any(v.extract(bad, list(range(v.cols)))) and v.rank() == allowed
        pivots = [groups[labels[i]][0][0]+1 for i in v.rref()[1]]
    return vectors.rank(), allowed, tensors, pivots


def ranks(shape):
    P = [p for p in permutations(D) if tuple(shape[j] for j in p) == shape]
    acts = [lambda a, p=p: tuple(sorted(p[j] for j in a)) for p in P]
    pairs = [lambda t, p=p: (p[t[0]], tuple(sorted(p[k] for k in t[1]))) for p in P]
    np = len(list(orbit(planes, acts)))
    nj = len(list(orbit(jets, pairs)))
    nf, n6, tensors, pivots = cubics(acts, 1)
    nd, nd6, _, _ = cubics(acts, -1)

    def relation(js, k=None):
        v = s.zeros(104, 1)
        for p in P:
            for j, ab, coeff in js:
                v[jets.index((p[j], tuple(sorted(p[a] for a in ab))))] += coeff
            if k is not None:
                v[24:, 0] -= tensors[p[k],]
        return v

    rel = [relation([(j, set(t)-{j}, 1) for j in t]) for t in combinations(D, 3)]
    rel += [relation([(j, ab, -1 if j in ab else 1) for j in D]) for ab in planes]
    rel += [relation([(j, (j, k), 1) for j in D if j != k], k) for k in D]
    loss = s.Matrix.hstack(*rel).rank()
    return (np, nj, nf, n6, nd, nd6, loss, nj+n6-loss), pivots


if __name__ == "__main__":
    for shape in ((1,2,3,4), (1,1,2,3), (1,1,2,2), (1,1,1,2), (1,1,1,1)):
        actual, pivots = ranks(shape)
        expected = {
            (1,2,3,4): (6,24,5,3,1,1,13,14),
            (1,1,2,3): (4,14,3,2,1,1,9,7),
            (1,1,2,2): (3,8,2,1,1,1,6,3),
            (1,1,1,2): (2,6,1,1,1,1,5,2),
            (1,1,1,1): (1,2,0,0,1,1,2,0),
        }
        assert actual == expected[shape]
        print(shape, actual, pivots)
