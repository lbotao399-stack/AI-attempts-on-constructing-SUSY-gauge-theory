"""Test the coweight projection against translated grids on permutation covers."""
from itertools import combinations, product
from pathlib import Path
from random import Random
from runpy import run_path
from unittest import TestCase, main

from sympy import Matrix, eye, zeros

ref = run_path(str(Path(__file__).with_name("component_index.py")))
TwistedIndex, coboundary = ref["TwistedIndex"], ref["coboundary"]
pairs = tuple(combinations(range(4), 2))


def power(p, n):
    q = tuple(range(len(p)))
    if n < 0:
        p = tuple(p.index(i) for i in q)
    for _ in range(abs(n)):
        q = tuple(p[i] for i in q)
    return q


def label(s, row):
    return s.center.index(tuple(x % 1 for x in row))


def translate_value(p, x, v):
    q = power(p, x)
    return v[list(q), :]


def path(v, direction):
    # Return (axis, sign, exponent of the generator at the lower endpoint).
    x = 0
    for i, j in enumerate(v):
        for _ in range(abs(int(j))):
            if j < 0:
                x -= direction[i]
            yield i, 1 if j > 0 else -1, int(x)
            if j > 0:
                x += direction[i]


def pullback(v, p, direction, B):
    paths = [list(path(w, direction)) for w in B.columnspace()]
    assert len(paths) == 4 and B.det() > 0
    # Use the original column order also on a non-primitive cover.
    assert all(w == B.col(i) for i, w in enumerate(B.columnspace()))
    result = []
    for u, w in pairs:
        x = zeros(len(p), 1)
        for (i, s, a), (j, t, b) in product(paths[u], paths[w]):
            if i != j:
                k = pairs.index((min(i, j), max(i, j)))
                y = translate_value(p, a+b, v[k])
                x += (1 if i < j else -1)*s*t*y
        result.append(x)
    return result


def check_on_cover(test, name, copies, automorphism, seed):
    # g cycles the sheets and has the given diagram monodromy on returning.
    r = len(automorphism)
    n = r*copies
    g = tuple(range(r, n))+tuple(automorphism)
    random = Random(seed)
    T = eye(4)
    for _ in range(7):
        i, j = random.sample(range(4), 2)
        T[i, :] += random.choice((-1, 1))*T[j, :]
    T[0, :] += T[1, :]
    A = [power(g, int(v)) for v in T.row(0)]
    solver = TwistedIndex(name, copies, A)
    s = solver.s
    fixed = [c for c in s.center if tuple(c[i] for i in automorphism) == c]
    P = eye(4)
    P[0, 0] = copies
    bases = T.inv()*P
    test.assertEqual(bases.det(), copies)
    d1 = coboundary([eye(n)[list(p), :] for p in A], 1)
    seen = set()
    for _ in range(9):
        def random_centers(count):
            return Matrix([x for _ in range(count) for x in random.choice(s.center)])
        # In the starting coordinates only the first generator acts.
        v = [random_centers(copies) for _ in range(3)]
        v += [Matrix(random.choice(fixed)*copies) for _ in range(3)]
        y = pullback(v, g, (1, 0, 0, 0), T)
        z = pullback(y, g, tuple(T.row(0)), bases)
        # Sum the mixed components along the sheets. The projection uses
        # neither this formula nor the paths in pullback.
        lifted = [sum((x[i:i+r, :] for i in range(0, n, r)), zeros(r, 1))
                  for x in v[:3]]+[x[:r, :] for x in v[3:]]
        expected = s.fraction([label(s, x) for x in lifted])
        read = s.fraction([label(s, x[:r, :]) for x in z])
        test.assertEqual(read, expected)
        seen.add(expected)
        for delta in (zeros(6*n, 1), d1*random_centers(4*copies)):
            shifted = Matrix.vstack(*y)+delta
            flux = [[label(s, shifted[n*i+j:n*i+j+r, :]) for j in range(0, n, r)]
                    for i in range(6)]
            out, = solver.residues(flux)
            test.assertEqual(out.fraction, read)
            test.assertEqual(out.index, (-2*s.hdual*read) % (2*s.hdual))
    print(name, copies, "cover determinant", bases.det(), "generator powers",
          list(T.row(0)), "fractions", sorted(seen))
    return seen


class Indices(TestCase):
    def test_oblique(self):
        self.assertGreater(len(check_on_cover(self, "A2", 3, (0, 1), 11)), 1)
        self.assertGreater(len(check_on_cover(self, "A3", 2, (2, 1, 0), 17)), 1)
        self.assertGreater(len(check_on_cover(self, "D4", 2, (0, 1, 3, 2), 7)), 1)
        self.assertEqual(check_on_cover(self, "D4", 2, (2, 1, 3, 0), 9), {0})

    def test_diagrams(self):
        for name, D, order in [
                ("A2", (1, 0), 1), ("A3", (2, 1, 0), 2),
                ("A5", (4, 3, 2, 1, 0), 2), ("D4", (0, 1, 3, 2), 2),
                ("D4", (2, 1, 3, 0), 1), ("D5", (0, 1, 2, 4, 3), 2),
                ("D6", (0, 1, 2, 3, 5, 4), 2), ("E6", (4, 3, 2, 1, 0, 5), 1)]:
            J = TwistedIndex(name, actions=[D, None, None, None])
            s, seen = J.s, set()
            fixed = [j for j, c in enumerate(s.center) if tuple(c[i] for i in D) == c]
            self.assertEqual(len(fixed), order)
            for u, v in product(range(len(s.center)), repeat=2):
                flux = [(x,) for x in (u, 0, 0, 0, 0, v)]
                if v not in fixed:
                    with self.assertRaises(ValueError):
                        J.residues(flux)
                    continue
                residue, = J.residues(flux)
                self.assertEqual(residue.fraction, s.pairing(u, v))
                seen.add(residue.index)
            expected = {0} if order == 1 else {0, s.hdual}
            self.assertEqual(seen, expected)
            print(name, D, "residues", sorted(seen))

    def test_more_orbits(self):
        A = (1, 0, 3, 2, 4)
        B = (0, 1, 3, 2, 4)
        J = TwistedIndex("A1", 5, [A, B, None, None])
        v = [(1, 0, 1, 0, 1)]+[(0,)*5]*4+[(1,)*5]
        out = J.residues(v)
        self.assertEqual([x.orbit for x in out], [(0, 1), (2, 3), (4,)])
        self.assertEqual([x.index for x in out], [2, 2, 2])
        with self.assertRaises(ValueError):
            TwistedIndex("A2", 2, [(0, 2, 1, 3)]*4)
        with self.assertRaises(ValueError):
            TwistedIndex("D4", 1, [(2, 1, 3, 0), (0, 1, 3, 2), None, None])


if __name__ == "__main__":
    main()
