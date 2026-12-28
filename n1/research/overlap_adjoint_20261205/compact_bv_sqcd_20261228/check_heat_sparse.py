"""Signs, boundary projections and reflection charges of heat_sparse.md."""
from itertools import combinations, permutations, product
from unittest import TestCase, main

import numpy as np


def cells(shape):
    directions = range(len(shape))
    faces = list(combinations(directions, 2))
    for x in product(*map(range, shape)):
        yield x, (), "site"
        for d in directions:
            yield x, (d,), "link"
            yield x, (d,), "hop"
        for plane in faces:
            yield x, plane, "face"


def charges(shape, data):
    m = np.zeros(shape, dtype=int)
    for x, dims, _kind in data:
        for bits in product((0, 1), repeat=len(dims)):
            y = list(x)
            for d, b in zip(dims, bits, strict=True):
                y[d] = (x[d]+b) % shape[d]
            m[tuple(y)] += 1
    return m


def update(data, shape, d, a):
    n = shape[d]
    result = set()
    for x, dims, kind in data:
        u = x[d]
        if d in dims and (u-a+1) % (n//2) == 0:
            # A cell meeting the cut, kept on either choice.
            result.add((x, dims, kind))
        elif (u-a) % n < n//2:
            y = list(x)
            y[d] = (2*a-1-u-(d in dims)) % n
            result.add((x, dims, kind))
            result.add((tuple(y), dims, kind))
    return result


def duplicate(m, d, a):
    u = np.arange(m.shape[d])
    return np.take(m, np.where((u-a) % len(u) < len(u)//2,
                               u, (2*a-1-u) % len(u)), axis=d)


def spread(data, shape):
    starts = list(np.argwhere(charges(shape, data) > 0)[0])
    for d, n in enumerate(shape):
        size = 1
        while size < n:
            data = update(data, shape, d, starts[d])
            size = min(n, 2*size)
            starts[d] = (starts[d]-size//2) % n
    return data


def action(g, h):
    perms = list(permutations(range(3)))
    out = np.zeros((6, 6))
    for j, row in enumerate(perms):
        # Left and right actions on one tangential gauge slot.
        u = tuple(g[row[h.index(i)]] for i in range(3))
        out[perms.index(u), j] = 1.
    return out


class Sparse(TestCase):
    def test_crossings(self):
        rng = np.random.default_rng(72196)
        cuts = 0
        for shape in ((2,)*4, (2, 6, 4, 2), (4, 10, 2, 4), (6, 14)):
            all_cells = list(cells(shape))
            for _ in range(6):
                data = {e for e, b in zip(all_cells, rng.random(len(all_cells)),
                                            strict=True) if b < .145}
                m = charges(shape, data)
                self.assertEqual(m.sum(), sum(2**len(c[1]) for c in data))
                for d, n in enumerate(shape):
                    for a in range(n//2):
                        plus = charges(shape, update(data, shape, d, a))
                        minus = charges(shape, update(data, shape, d, a+n//2))
                        np.testing.assert_array_equal(plus, duplicate(m, d, a))
                        np.testing.assert_array_equal(minus, duplicate(m, d, a+n//2))
                        self.assertEqual(2*m.sum(), plus.sum()+minus.sum())
                        cuts += 1
            for e in [c for c in all_cells if not any(c[0])]:
                self.assertGreaterEqual(charges(shape, spread({e}, shape)).min(), 1)
        print("tested", cuts, "antipodal cut pairs")

    def test_s3_projection(self):
        rng = np.random.default_rng(2149)
        group = list(permutations(range(3)))
        unit = group[0]
        # One integration at the left acts simultaneously on a spin color
        # and the gauge slot. Another link acts on the right and is fixed.
        def rep(g, h):
            return np.kron(np.eye(3)[:, g], action(g, h))
        P = sum(rep(g, unit) for g in group)/len(group)
        Q = sum(rep(unit, h) for h in group)/len(group)
        norm = np.linalg.norm
        self.assertLess(norm(P@P-P)+norm(P.T-P)+norm(P@Q-Q@P), 1e-14)
        x, y = rng.normal(size=(2, 18))+1j*rng.normal(size=(2, 18))
        v = P@(np.eye(18)-Q)@x
        self.assertGreater(norm(v), .01)
        for h in group:
            U = rep(unit, h)
            self.assertLess(norm(U.T@U-np.eye(18))+norm(P@U-U@P), 1e-14)
            self.assertLessEqual(abs(np.vdot(y, P@U@x)), norm(P@x)*norm(P@y)+1e-13)
            # A second Haar projector in the norm would lose this term.
            self.assertGreater(abs(np.vdot(U@v, P@U@v)), .0001)
            self.assertLess(norm(Q@v), 1e-14)

    def test_odd_insertions(self):
        # A word contains local odd slots on either half, a paired odd
        # insertion, an odd crossing channel, or an identity layer.
        letters = ((1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1), (0, 0, 0))

        def phase(word):
            p, q, ch = zip(*word, strict=True)
            swaps = sum(x*sum(p[i+1:]) for i, x in enumerate(q))
            return (-1)**swaps * 1j**sum(ch)

        seen = set()
        count = 0
        for seq in product(letters, repeat=6):
            p, q, ch = zip(*seq, strict=True)
            if sum(p) % 2 or sum(q) % 2:
                continue
            # Count inversions by directly sorting independent odd factors.
            half = [i for x in seq for i in range(2) if x[i]]
            swaps = 0
            while any(half[i-1] > half[i] for i in range(1, len(half))):
                j = next(i for i in range(1, len(half)) if half[i-1] > half[i])
                half[j-1:j+1] = [0, 1]
                swaps += 1
            self.assertEqual(phase(seq), (-1)**swaps * 1j**sum(ch))
            seen.add(phase(seq))
            for k in (0, 1):
                doubled = tuple((x[k], x[k], x[2]) for x in seq)
                paired = sum(x[k]-x[2] for x in seq)
                self.assertEqual(phase(doubled)*1j**paired, 1.)
            count += 1
        self.assertEqual(seen, {1, -1, 1j, -1j})
        print("tested", count, "nonvanishing parity patterns")


if __name__ == "__main__":
    main()
