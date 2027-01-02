"""Free cohomology characters and the nonzero exterior minor in ring.md."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from sympy import Matrix


def multiplicities(top):
    # E, twice left weight, two A2 coordinates, number of odd letters.
    out = {(0, 0, 0, 0, 0): 1}
    positive = [(1, 0), (0, 1), (1, 1)]
    adj = positive + [(0, 0)] * 2 + [(-i, -j) for i, j in positive]
    for e in range(1, top + 1):
        for f in (1, 0):
            spin2 = e if f else e - 2
            for z, (a, b) in product(range(-spin2, spin2+1, 2), adj):
                tmp = defaultdict(int)
                for (i, j, x, y, k), v in out.items():
                    max_m = min((top-i)//e, 1 if f else top)
                    for m in range(max_m + 1):
                        tmp[i+m*e, j+z*m, x+a*m, y+b*m, k+f*m] += v
                out = tmp
    for a, b in positive:
        tmp = defaultdict(int)
        for (i, j, x, y, k), v in out.items():
            tmp[i, j, x, y, k] += v
            tmp[i, j, x+a, y+b, k] -= v
        out = tmp
    return {(e, j): [out[e, j, 0, 0, k] - out[e, j+2, 0, 0, k]
                     for k in range(e+1)]
            for e in range(2, top+1) for j in range(e+1)}


def add(*args):
    out = defaultdict(int)
    for v in args:
        for a, x in v.items():
            out[a] += x
    return {a: x for a, x in out.items() if x}


def mul(n, v):
    return {a: n*x for a, x in v.items() if n*x}


def wedge(u, v):
    out = defaultdict(int)
    for a, x in u.items():
        for b, y in v.items():
            if a & b:
                continue
            n = sum((a >> (i+1)).bit_count()
                    for i in range(b.bit_length()) if (b >> i) & 1)
            out[a | b] += (-1)**n*x*y
    return add(out)


def derivative(x, i):
    return {a ^ (1 << i): (-1)**((a & ((1 << i)-1)).bit_count())*v
            for a, v in x.items() if (a >> i) & 1}


# Traceless three-by-three matrices. Last diagonal is fixed by the first two.
def matrix(t):
    letters = [{1 << (8*t+i): 1} for i in range(8)]
    letters.append(mul(-1, add(letters[0], letters[4])))
    return [letters[3*i:3*i+3] for i in range(3)]


A, B = matrix(0), matrix(1)
basis = [Matrix(3, 3, lambda a, b: A[a][b].get(1 << i, 0)) for i in range(8)]
metric = Matrix(8, 8, lambda i, j: (basis[i]*basis[j]).trace())
dual = (3 * metric.inv()).tolist()
assert metric.det() == -3


@lru_cache(None)
def tr(word, b=None):
    m = [[{0: int(i == j) if b is None else int(basis[b][i, j])}
          for j in range(3)] for i in range(3)]
    for t in word:
        n = (A, B)[t]
        m = [[add(*(wedge(m[i][k], n[k][j]) for k in range(3)))
              for j in range(3)] for i in range(3)]
    return add(*(m[i][i] for i in range(3)))


def bracket(e, v):
    # linear g, derivative with respect to lambda_1, and 3 times inverse trace
    return add(*(mul(int(dual[i][j]), wedge(derivative(e, i), v[j]))
                 for i, j in product(range(8), repeat=2) if dual[i][j]))


def shift(x, t):
    return add(*(wedge({1 << (i+(1-t)*8): 1}, derivative(x, i+8*t))
                 for i in range(8)))


def singlet(v):
    assert all((a & 255).bit_count() == (a >> 8).bit_count() == 3 for a in v)
    for j in (1, 2, 3):
        v = add(mul(j*(j+1), v), mul(-1, shift(shift(v, 0), 1)))
    assert not shift(v, 0) and not shift(v, 1)
    return v


def conjugate(v):
    # -transpose in each matrix. Transposition in the eight free coordinates
    # is a permutation, with exterior signs from putting it back in order.
    pm = [0, 3, 6, 1, 4, 7, 2, 5]
    out = {}
    for a, x in v.items():
        seq = [8*(i//8)+pm[i % 8] for i in range(16) if (a >> i) & 1]
        n = len(seq)+sum(i > j for k, i in enumerate(seq) for j in seq[k+1:])
        out[sum(1 << i for i in seq)] = (-1)**n*x
    return out


if __name__ == "__main__":
    dims = multiplicities(6)
    for key, expected in [((3, 3), [0, 0, 1, 1]),
                          ((4, 2), [0, 2, 3, 2, 1]),
                          ((5, 1), [1, 3, 5, 6, 4, 1]),
                          ((6, 0), [1, 3, 8, 10, 5, 4, 3])]:
        assert dims[key] == expected
        print(key, dims[key])
    x = tr((0, 0, 0))
    e = tr((0, 0, 0, 1))
    v = [add(tr((0, 1, 1), i), tr((1, 1, 0), i),
             mul(-2, tr((1, 0, 1), i))) for i in range(8)]
    assert e and conjugate(e) == mul(-1, e) and not shift(e, 1)
    assert x and conjugate(x) == x and not shift(x, 1)
    assert any(v) and not any(shift(a, 0) for a in v)
    for i, j in enumerate([0, 3, 6, 1, 4, 7, 2, 5]):
        assert mul(-1, conjugate(v[i])) == mul(-1, v[j])
    z = singlet(bracket(e, v))
    k = singlet(wedge(x, tr((1, 1, 1))))
    r = singlet(wedge(bracket(x, [tr((1, 1), i) for i in range(8)]), tr((0, 1))))
    assert all(conjugate(u) == u for u in (z, k, r))
    minor = Matrix([[u.get(a, 0) for a in (1865, 1880, 2827)] for u in (z, k, r)])
    assert minor.det() == 87071293440
    print(minor, "determinant", minor.det())
