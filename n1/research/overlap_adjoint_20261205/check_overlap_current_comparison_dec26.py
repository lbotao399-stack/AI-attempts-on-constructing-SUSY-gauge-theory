"""Exact finite checks for the low-field comparison on the adjoint trajectory.

Run with Python 3.13 or 3.14. These examples test algebra, signs, counts and
the integrity of proof inputs. They do not certify any analytic limit.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_current_comparison_conditions_dec26.md": "ae7c63a66482e8f2e0b323504398db8960f513b5",
    "overlap_current_comparison_conditions_review_dec26.md": "d77119a1644203ac21eb3f02fb7b0a4205db3218",
    "overlap_current_comparison_contacts_dec26.md": "4672fd94a4703353106bbe6690ebfc8e80f1a6c3",
    "overlap_current_comparison_contacts_review_dec26.md": "1d6da273068fd9fd0639964bd463e9e7b456f3c8",
    "overlap_current_comparison_matching_dec26.md": "9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1",
    "overlap_current_comparison_matching_review_dec26.md": "dac60f2a2283f117cf16b3806d955c3a41353aa1",
    "overlap_current_comparison_pairs_dec26.md": "afee01fdb6a2ebaca66c442a0aa0c946d896894d",
    "overlap_current_comparison_pairs_review_dec26.md": "1693cfc35f5f76e2fc52b53ed2c2184bb3150ee8",
    "overlap_current_comparison_window_dec26.md": "30e69f27b1122fcdf20d753172373db4d7d575d8",
    "overlap_current_comparison_window_review_dec26.md": "253a1f0f939bde299daed6c806a5c12ce07e7ca0",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def transpose(a):
    return tuple(zip(*a, strict=True))


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def scale(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def minus(a, b):
    return add(a, scale(-1, b))


def mul(a, b, *rest):
    for matrix in (b, *rest):
        cols = transpose(matrix)
        a = tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                        for col in cols) for row in a)
    return a


def inverse(a):
    # Exact row reduction, allowing noncommuting transfer matrices.
    n = len(a)
    rows = [list(map(F, r+s)) for r, s in zip(a, eye(n), strict=True)]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j and rows[j][i]:
                rows[j] = [x-rows[j][i]*y
                           for x, y in zip(rows[j], rows[i], strict=True)]
    return tuple(tuple(r[n:]) for r in rows)


def blocks(a, b, c, d):
    return tuple(x+y for x, y in zip(a+c, b+d, strict=True))


def graph(x):
    # The coordinates of a map from plus to minus spin need not be diagonal.
    n = len(x)
    point = eye(n) + x
    projection = mul(point, inverse(mul(transpose(point), point)), transpose(point))
    raw = mul(point, tuple(row+(0,)*n for row in eye(n)))
    return raw, projection


def exterior_square(a):
    pairs = list(combinations(range(len(a)), 2))
    return tuple(tuple(a[i][k]*a[j][l]-a[i][l]*a[j][k] for k, l in pairs)
                 for i, j in pairs)


def reversal(m):
    return (-1)**(m*(m-1)//2)


def partitions(n):
    if n == 0:
        yield ()
    else:
        for p in partitions(n-1):
            yield p+((n-1,),)
            for i in range(len(p)):
                yield p[:i]+(p[i]+(n-1,),)+p[i+1:]


def parity(word):
    return (-1)**sum(i > j for i, j in combinations(word, 2))


def times(a, b, odd):
    # Ordered nilpotent sources. Even labels commute and also square to zero.
    out = defaultdict(F)
    for u, x in a.items():
        for v, y in b.items():
            if set(u).isdisjoint(v):
                sign = (-1)**sum(i > j for i in u if i in odd for j in v if j in odd)
                out[tuple(sorted(u+v))] += sign*x*y
    return {indices: c for indices, c in out.items() if c}


def series(a, odd, n, log=False):
    # Logarithm of 1+a or exponential of a for a with zero constant term.
    assert () not in a
    power = {(): F(1)}
    out = defaultdict(F, {} if log else power)
    for degree in range(1, n+1):
        power = times(power, a, odd)
        if not power:
            break
        factor = F((-1)**(degree+1), degree) if log else F(1, factorial(degree))
        for word, c in power.items():
            out[word] += factor*c
    return {indices: c for indices, c in out.items() if c}


class Comparison(unittest.TestCase):
    def test_proof_inputs_and_scientific_reviews(self):
        self.assertEqual(len(PINS), 10)
        total = 0
        for file, pin in PINS.items():
            path = ROOT/file
            self.assertEqual(blob(path), pin, file)
            doc = path.read_text(encoding="utf-8")
            if "_review_" in file:
                self.assertIn(PINS[file.replace("_review_", "_")], doc)
                self.assertRegex(doc, r"/root/(?:folded_review|heat_audit)")
                continue
            self.assertIn("693327be07b624cd7c98344da10f6c6bab533fbb", doc)
            self.assertIn("232d38767ed2b5d65f395c4dae0afffce25257f7", doc)
            refs = re.findall(r"^\* \[.*?\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*\.",
                              doc, re.M)
            self.assertGreater(len(refs), 0)
            self.assertEqual(len(refs), len(re.findall(r"^\* \[", doc, re.M)))
            for name, digest in refs:
                self.assertEqual(blob(ROOT/name), digest, (file, name))
            total += len(refs)
        self.assertEqual(total, 87)

    def test_raw_and_regular_graph(self):
        for i, j in product(range(-4, 5), repeat=2):
            x = ((F(i, 3), F(j+2, 5)), (F(i*j, 7), F(2-i, 9)))
            m, p = graph(x)
            self.assertEqual(mul(m, m), m)
            self.assertEqual(mul(p, p), p)
            self.assertEqual(transpose(p), p)
            self.assertEqual(mul(p, m), m)
            self.assertEqual(mul(m, p), p)
            comp = minus(eye(4), p)
            self.assertEqual(mul(p, m, comp), minus(m, p))
            self.assertEqual(mul(p, minus(eye(4), m), comp), minus(p, m))
            self.assertNotEqual(m, minus(m, p))

    def test_gauge_fluctuation_cannot_be_dropped(self):
        # Joint precision on fine and coarse coordinates, on a transverse cut.
        # Evaluate the same curl covariance by both Gaussian elimination orders.
        for k in range(1, 14):
            base = ((k+2, 1, 0), (1, k+3, -1), (0, -1, k+1))
            q = ((1, F(k, 7), 0), (F(2, 5), -1, F(k, 9)))
            noise = ((F(1, k+1), 0), (0, F(k, k+3)))
            f = inverse(base)
            coarse = add(mul(q, f, transpose(q)), noise)
            fluctuation = inverse(add(base, mul(transpose(q), inverse(noise), q)))
            lift = mul(fluctuation, transpose(q), inverse(noise))
            self.assertEqual(lift, mul(f, transpose(q), inverse(coarse)))
            lifted = mul(lift, coarse, transpose(lift))
            curl = ((1, -1, 0), (0, 1, -1))
            observed = mul(curl, f, transpose(curl))
            self.assertNotEqual(observed, mul(curl, lifted, transpose(curl)))
            self.assertEqual(observed, mul(curl, add(lifted, fluctuation), transpose(curl)))
            self.assertEqual(inverse(coarse),
                             minus(inverse(noise), mul(inverse(noise), q, lift)))

    def test_reflected_free_matrices(self):
        # Remove the common factor 1/pi^2 from each elementary contraction.
        j = ((0, 1), (-1, 0))
        zero = scale(0, j)
        charge = blocks(scale(-1, j), zero, zero, j)
        gamma4 = blocks(zero, eye(2), eye(2), zero)
        reflection = mul(charge, gamma4)
        planes = list(combinations(range(4), 2))
        for r in (F(1, 3), F(1), F(9, 4)):
            source = scale(-1/r**3, mul(gamma4, inverse(charge)))
            spin = scale(-1, source)
            self.assertEqual(mul(reflection, spin), scale(1/r**3, eye(4)))
            # The first minus reverses the reflected pair. The second is Wick order.
            pair = mul(scale(-1, exterior_square(reflection)),
                       scale(-1, exterior_square(spin)))
            self.assertEqual(scale(3, pair), scale(3/r**6, eye(6)))

            def second(i, j):
                return (2*(i == j)-8*(i == 3 and j == 3))/r**4

            def cross(p, q):
                i, j = p
                k, l = q
                return ((j == l)*second(i, k)-(j == k)*second(i, l)
                        -(i == l)*second(j, k)+(i == k)*second(j, l))

            indices = list(product(planes, range(4)))
            rows = mul(reflection, spin)
            gram = tuple(tuple(3*(-1)**(3 in p)*cross(p, q)*rows[i][j]
                               for q, j in indices) for p, i in indices)
            self.assertEqual(gram, scale(12/r**7, eye(24)))

    def test_ordered_inverses_and_congruence(self):
        for n in (6, 24):
            # Two prescriptions with unequal numbers of noncommuting steps.
            mats = [tuple(tuple(int(i == j)+z*int(i == (j+1) % n and j % 2 == b)
                                for j in range(n)) for i in range(n))
                    for b, z in ((0, 2), (1, 3), (0, -1))]
            a, b, c = mats
            self.assertNotEqual(mul(a, b), mul(b, a))
            c1 = scale(F(2, 5), mul(inverse(b), inverse(a)))
            c2 = scale(F(7, 9), mul(inverse(c), inverse(a), inverse(b)))
            u = mul(inverse(c2), c1)
            self.assertEqual(mul(c2, u), c1)
            self.assertEqual(mul(inverse(c1), c2), inverse(u))
            gram = add(scale(5, eye(n)), minus(a, transpose(a)))
            first = mul(transpose(c1), gram, c1)
            second = mul(transpose(c2), gram, c2)
            self.assertNotEqual(first, transpose(first))
            self.assertEqual(first, mul(transpose(u), second, u))
            def sym(z):
                return scale(F(1, 2), add(z, transpose(z)))
            self.assertEqual(sym(first), mul(transpose(u), sym(second), u))
            self.assertEqual(sym(first), scale(5, mul(transpose(c1), c1)))

    def test_scale_and_slot_cancellation(self):
        for n, k in ((0, 2), (1, 1)):
            w = F(4*n+3*k, 2)
            for steps in range(1, 8):
                # Choose squares so all fractional powers have rational values.
                for ratios in product((9, 81), repeat=steps):
                    t = [F(1, i+2) for i in range(steps+1)]
                    h = [F(2)**min(i, 3) for i in range(steps+1)]
                    eps = F(1, prod(ratios))
                    sqrt_beta = F(19, 3)
                    def weight(i):
                        return t[i]**n*h[i]**k

                    lifts = [F(1, (3 if l == 9 else 9)**int(2*(4-w))) *
                             weight(i+1)/weight(i) for i, l in enumerate(ratios)]
                    restored = weight(0)*sqrt_beta**n*prod(lifts)/weight(-1)
                    self.assertEqual(restored**2, eps**int(2*(4-w))*sqrt_beta**(2*n))
                    self.assertEqual(restored**2*eps**int(2*w), eps**8*sqrt_beta**(2*n))

    def test_pair_recovery_on_six_tests(self):
        # A fixed, nonsymmetric invertible matrix. Individual tests can vanish.
        c = tuple(tuple((i+1)*(i == j)+3*(j == i+1) for j in range(6))
                  for i in range(6))
        g = tuple(tuple(4*(i == j)+(j == i+1)-(i == j+1) for j in range(6))
                  for i in range(6))
        self.assertEqual(add(g, transpose(g)), scale(8, eye(6)))
        ci, gi = inverse(c), inverse(g)
        # Every pair of the 24 odd labels with a common nonzero clover term.
        for i, j in combinations(range(24), 2):
            h1 = tuple(((i+1)**(a % 3+1)*(j+2),) for a in range(6))
            h2 = tuple(((j+1)**(a % 3+1)*(i+2),) for a in range(6))
            clover = tuple(((i-j)*(a+5),) for a in range(6))
            u = mul(ci, minus(h1, h2))
            delta = minus(add(h1, clover), add(h2, clover))
            readings = mul(g, ci, delta)
            self.assertEqual(mul(gi, readings), u)
            self.assertEqual(add(h2, mul(c, u)), h1)
            self.assertEqual(mul(ci, minus(h2, h1)), scale(-1, u))
        for v in eye(6):
            seen = transpose(mul(g, transpose((v,))))[0]
            self.assertIn(0, seen)
            self.assertEqual(mul(gi, transpose((seen,))), transpose((v,)))

    def test_allowed_diagonal_terms(self):
        fields = []
        scalars = []
        for m, b in product(range(14), repeat=2):
            if m+b < 2:
                continue
            w = 4-F(m, 2)-b
            if w >= (3 if m % 2 == 0 else F(7, 2)):
                fields.append((m, b, w))
            if m % 2 == 0 and w >= 0:
                scalars.append((m, b, w))
            for j in range(1+m//2):
                self.assertEqual(4-F(m-2*j, 2)-(b+j), w)
        self.assertEqual(fields, [(2, 0, 3)])
        self.assertEqual(len(scalars), 13)
        self.assertEqual(max(m+b for m, b, _ in scalars), 8)
        self.assertEqual(max(w for _, _, w in scalars), 3)

    def test_source_to_field_order_on_partitions(self):
        seen = 0
        # Singleton changes preserve parity. Every other nonzero block is even.
        for n in range(1, 8):
            for p in partitions(n):
                for pattern in product((0, 1), repeat=n):
                    counts = [sum(pattern[i] for i in block) for block in p]
                    if any(count % 2 for count, block in zip(counts, p) if len(block) > 1):
                        continue
                    order = tuple(i for block in p for i in block if pattern[i])
                    singleton_count = sum(count == 1 for count in counts)
                    # Convert blocks individually, then group and extract the whole word.
                    source = reversal(singleton_count)*parity(order)
                    for count, block in zip(counts, p):
                        if len(block) == 2 and count == 2:
                            source *= -1  # pair substitution or two-odd scalar
                        elif len(block) > 1:
                            source *= reversal(count)  # scalar in ordered sources
                    self.assertEqual(reversal(len(order))*source, parity(order))
                    self.assertEqual(reversal(len(order))*(1j**len(order)),
                                     1j**(len(order) % 2))
                    seen += 1
        # Exactly one parity constraint per nonsingleton block.
        expected = sum(2**(n-sum(len(b) > 1 for b in p))
                       for n in range(1, 8) for p in partitions(n))
        self.assertEqual(seen, expected)

    def test_disconnected_scalar_logarithm(self):
        # The completed pairing includes a scalar incident on a collapsed pair.
        odd = {0, 1, 2, 3, 6, 7}
        for r in range(-5, 6):
            extra = {(0, 1): F(-3), (2, 6): F(7), (4, 5): F(1, 2),
                     (0, 1, 4): F(r), (0, 2, 3, 7): F(13, 5)}
            extra = {indices: x for indices, x in extra.items() if x}
            subset = {(4, 5): F(3), (6, 7): F(5), (0, 1): F(-5),
                      (2, 3): F(5, 2), (0, 1, 5): F(-7), (1, 6): F(1)}
            z2 = {(): 1, **subset}
            z1 = times(series(extra, odd, 8), z2, odd)
            self.assertEqual(z1.pop(()), 1)
            log1 = series(z1, odd, 8, log=True)
            log2 = series(subset, odd, 8, log=True)
            self.assertEqual({s: log1.get(s, 0)-log2.get(s, 0)
                              for s in log1.keys() | log2.keys()
                              if log1.get(s, 0) != log2.get(s, 0)}, extra)
            self.assertEqual(series(log1, odd, 8), {(): 1, **z1})
            # The even-word sign still intertwines exponentials and logarithms.
            def physical(z):
                return {s: reversal(len(set(s) & odd))*x for s, x in z.items()}
            self.assertEqual(series(physical(z1), odd, 8, log=True), physical(log1))

    def test_diagonal_jets_and_sampled_derivatives(self):
        # For a relative-coordinate monomial, differentiate at zero before smearing.
        for m, b in product(range(0, 9, 2), range(5)):
            w = 4-m//2-b
            if m+b < 2 or w < 0:
                continue
            d = 4*(m+b-1)
            monomials = [()]
            for degree in range(1, w+1):
                monomials.extend(u for u in product(range(d), repeat=degree)
                                 if tuple(sorted(u)) == u)
            for u, v in product(monomials, repeat=2):
                coeff = F(1)
                for j in set(u+v):
                    i, k = u.count(j), v.count(j)
                    coeff *= F(prod(range(i-k+1, i+1)), factorial(i)) if i <= k else 0
                self.assertEqual(coeff, int(u == v))

        # Modulo the geometric sum 1+z+...+z^(n-1), the derivative of
        # a Fourier mode can survive sampling only at an alias.
        for n in (3, 9, 27, 81):
            for k in range(-2*n, 2*n+1):
                for j in range(1, 4):
                    sums = [0]*n
                    for site in range(n):
                        sums[(site*k) % n] += k**j
                    # For composite n, group the repeated powers in their own order.
                    orbit = {site*k % n for site in range(n)}
                    self.assertEqual(len({sums[t] for t in orbit}), 1)
                    value = sums[0] if orbit == {0} else 0
                    self.assertEqual(value, n*k**j if k % n == 0 else 0)
                    if k == n:
                        self.assertNotEqual(value, 0)

    def test_weighted_sums_and_covered_cells(self):
        self.assertGreater(F(1, 20)-F(1, 100), F(1, 30))
        self.assertLess(F(101, 100)-7+F(1, 40), -5)
        self.assertLess(4+F(1, 10)-7+F(1, 40), -2)
        self.assertEqual(F(29, 10)-F(14, 5), F(1, 10))
        self.assertGreater(12*F(19, 20)+2*F(9, 20), 8)
        # Two labels per cell. Use integer fifth powers for (6).
        for cells in range(1, 5):
            labels = range(2*cells)
            for p in partitions(len(labels)):
                hit = [len({i//2 for i in block}) for block in p]
                self.assertGreaterEqual(sum(hit), cells)
                self.assertEqual(sum(map(len, p)), len(labels))
                self.assertTrue(all(14*m <= 28*(m-1) for m in hit if m >= 2))
                for base in (1, 3, 9):
                    weight = prod(F(base**(14*m), 7**(5*len(block)))
                                  for m, block in zip(hit, p))
                    self.assertGreaterEqual(weight, F(base**14, 7**10)**cells)
        for level in range(1, 31):
            d = 3**level
            side = 2*d//3
            self.assertEqual(side % 2, 0)
            self.assertEqual(F(d**4, side**4), F(3, 2)**4)

    def test_cover_and_order_restrictions(self):
        for j in range(6, 48):
            for previous in (j, j-1):
                if previous < 6:
                    continue
                for degree in range(4, previous+1):
                    p = degree-2
                    self.assertLessEqual(p, j-2)
                    self.assertGreaterEqual(previous+1, degree+1)
                    self.assertEqual(1+p+2, degree+1)
                    self.assertEqual(1+p+F(3, 2), degree+F(1, 2))
                    self.assertEqual(3+p, degree+1)
                    self.assertGreaterEqual(j+2, degree+2)
                    for r in range(degree+1, previous+2):
                        self.assertLessEqual(p*(r+1), (previous-2)*(previous+2))
        for count, m in product(range(1, 32), range(6, 48)):
            self.assertEqual(4*count-1+m*count-((m+4)*count+2), -3)
        for factor, k in ((5, 6), (4, 5)):
            for size in range(13):
                # Exact dyadic shell sum on the two sides of rR=1.
                radius = 2**size
                small = F(1, 1-F(1, 2**factor))*F(1, radius**factor)
                large = sum(F(1, 2**(i*factor)) * F(2**i, radius)**k
                            for i in range(size))
                self.assertLessEqual((small+large)*radius**factor, 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
