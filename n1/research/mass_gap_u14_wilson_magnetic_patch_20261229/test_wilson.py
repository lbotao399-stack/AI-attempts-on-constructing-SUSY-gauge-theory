"""Independent finite checks, using only Python integers and rational arithmetic."""
import itertools
import unittest
from fractions import Fraction as Q
from math import comb


def shift(z, j, n, d):
    return z[:j] + ((z[j] + d) % n,) + z[j+1:]


def face_row(b, i, j, n):
    # Link variables are addressed by their *tail*. Positive boundary orientation.
    return (((b, i), 1), ((shift(b, i, n, 1), j), 1),
            ((shift(b, j, n, 1), i), -1), ((b, j), -1))


def pivots(n):
    for z in itertools.product(range(n), repeat=4):
        if not any(z):
            continue
        h = next(i for i in range(4) if z[i])
        for j in range(4):
            if j == h:
                continue
            p = (shift(z, j, n, -1), j)
            band = 2 * (4 - min(h, j)) + int(j < h)
            yield p, (band, sum(z)), (shift(p[0], h, n, -1), min(h, j), max(h, j))


def times(x, y):
    # Quaternion group, ±1, ±i, ±j, ±k encoded as ±1, ±2, ±3, ±4.
    t = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    return (-1 if x*y < 0 else 1) * t[abs(x)-1][abs(y)-1]


def inv(x):
    return x if abs(x) == 1 else -x


def word(row, links):
    out = 1
    for p, sign in row:
        out = times(out, links[p] if sign > 0 else inv(links[p]))
    return out


class Wilson(unittest.TestCase):
    def test_triangular_minor_including_seams(self):
        for n in range(1, 8):
            data = list(pivots(n))
            height = {p: t for p, t, _ in data}
            self.assertEqual(len(height), 3*n**4 - 3)
            self.assertEqual(len({f for _, _, f in data}), len(height))
            wrapped = 0
            for p, t, f in data:
                row = face_row(*f, n)
                self.assertEqual(sum(abs(s) for a, s in row if a == p), 1)
                # In particular the selected minor has determinant ±1.
                for a, _ in row:
                    if a != p and a in height:
                        self.assertLess(height[a], t)
                        wrapped += int(height[a][1] >= t[1])
            # Address alone fails. Exercise this case rather than dropping it.
            self.assertEqual(wrapped > 0, n > 1)

    def test_gauge_and_single_link(self):
        # A discrete noncommuting check of the corner order and the Haar step.
        group = tuple(k for k in range(-4, 5) if k)
        self.assertNotEqual(times(2, 3), times(3, 2))
        for n in (2, 3):
            sites = list(itertools.product(range(n), repeat=4))
            frame = {z: group[(5*i+2) % 8] for i, z in enumerate(sites)}
            u = {(z, a): group[(3*i+5*a) % 8] for i, z in enumerate(sites)
                 for a in range(4)}
            v = {(z, a): times(times(frame[z], x), inv(frame[shift(z, a, n, 1)]))
                 for (z, a), x in u.items()}
            for p, _, f in pivots(n):
                r = face_row(*f, n)
                g = frame[f[0]]
                self.assertEqual(word(r, v), times(times(g, word(r, u)), inv(g)))
                prior = u[p]
                values = []
                for q in group:
                    u[p] = q
                    values.append(word(r, u))
                u[p] = prior
                self.assertCountEqual(values, group)

    def test_radial_coefficients(self):
        # Even moments of one coordinate on S³. Compare each power of β
        # in β E[(1-x²) exp(βx)] = 3 E[x exp(βx)].
        def moment(k):
            j = k//2
            return Q(0) if k % 2 else Q(comb(2*j, j), (j+1)*4**j)
        self.assertEqual(moment(0), 1)
        self.assertEqual(moment(2), Q(1, 4))
        self.assertEqual(moment(1), 0)
        for k in range(1, 129):
            self.assertEqual(k*(moment(k-1)-moment(k+1)), 3*moment(k+1))

    def test_orbit_and_seam_counts(self):
        for n in range(2, 8):
            points = list(itertools.product(range(n), repeat=4))
            edges = {(z, i) for z in points for i in range(4)}
            tree = set()
            for z in points[1:]:
                i = next(j for j in range(4) if z[j])
                b = shift(z, i, n, -1)
                self.assertEqual(sum(z), sum(b)+1)
                tree.add((b, i))
            self.assertEqual(len(tree), n**4-1)
            rest = edges - tree - {p for p, _, _ in pivots(n)}
            self.assertEqual(rest, {(shift(points[0], i, n, -1), i) for i in range(4)})

    def test_relative_cut_is_sharp(self):
        # Endpoints of the scalar relative-error estimate. The numerator
        # can be complex and the denominator is a positive real.
        for j in range(1, 16):
            eta = Q(1, 2**j)
            for a in (-eta, eta):
                for b in (Q(0), eta):
                    self.assertLessEqual(abs((1+a)/(1-b) - 1), 4*eta)
            self.assertEqual(abs((1+eta)/(1-eta) - 1), 2*eta/(1-eta))


if __name__ == "__main__":
    unittest.main()
