"""Exact finite controls for the physical current on the common schedule.

Python 3.13 or 3.14, standard library. The algebra checks do not test
continuum or volume convergence, decay of an array, or a spectral gap.
"""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_physical_current_breaking_dec26.md": "477bdb1d3696b666bd5bb1da8248c4c04b4c15c4",
    "overlap_physical_current_breaking_review_dec26.md": "fb2addebde933c5c3ba594ccc30870086316113c",
    "overlap_physical_current_deletions_dec26.md": "edab90a8a9682744de1942fb76ac6a3278f9a0cc",
    "overlap_physical_current_deletions_review_dec26.md": "e37f30bec79d34c644d7b8efa0071c161dda6160",
    "overlap_physical_current_line_dec26.md": "033ce6d20691f5d7dcf0cb69eda3142b63755f15",
    "overlap_physical_current_line_review_dec26.md": "ddc284d9e7a5afead7b32484769f3c4c0b3ea9f0",
    "overlap_physical_current_local_dec26.md": "1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1",
    "overlap_physical_current_local_review_dec26.md": "3f1953b7322d6cc1f82ba6664a416b536dbb7a79",
    "overlap_physical_current_normalization_dec26.md": "fde0603d4a872a79d59330396ea202445539385f",
    "overlap_physical_current_normalization_review_dec26.md": "1b1c222ae0d14e5cba05aa75ba9986ac8f5249ca",
    "overlap_physical_current_rank_dec26.md": "680870b84f434651c43bf73965bf221847f8dded",
    "overlap_physical_current_rank_review_dec26.md": "92cb7321c26190ed1732bfa09fb232e0de10c6ac",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def transpose(a):
    return tuple(zip(*a, strict=True))


def scale(s, a):
    return tuple(tuple(s*x for x in r) for r in a)


def plus(a, b):
    return tuple(tuple(x+y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def times(a, *tail):
    for b in tail:
        cols = transpose(b)
        a = tuple(tuple(sum(x*y for x, y in zip(r, c, strict=True))
                        for c in cols) for r in a)
    return a


def reduce_rows(a):
    rows = [list(map(F, r)) for r in a]
    n = 0
    for c in range(len(rows[0])):
        h = next((i for i in range(n, len(rows)) if rows[i][c]), None)
        if h is None:
            continue
        rows[h], rows[n] = rows[n], rows[h]
        rows[n] = [x/rows[n][c] for x in rows[n]]
        for i in range(len(rows)):
            if i != n and rows[i][c]:
                rows[i] = [x-rows[i][c]*y for x, y in zip(rows[i], rows[n], strict=True)]
        n += 1
        if n == len(rows):
            break
    return n, rows


def rank(a):
    return reduce_rows(a)[0]


def inverse(a):
    n = len(a)
    _, rows = reduce_rows([tuple(x)+y for x, y in zip(a, eye(n), strict=True)])
    if tuple(tuple(r[:n]) for r in rows) != eye(n):
        raise ValueError("singular")
    return tuple(tuple(r[n:]) for r in rows)


def coordinates(indices, terms):
    return tuple(terms.get(i, 0) for i in indices)


def free_divergence(first, second):
    # Coefficients of F X times the total two-particle momentum.
    # The eight commuting spinor entries are independent indeterminates.
    fields = list(combinations_with_replacement((0, 1), 2))
    directions = list(product(range(2), repeat=2))
    inputs = list(product(fields, range(2), directions))
    rows = defaultdict(lambda: [0]*len(inputs))
    for k, ((i, j), l, (u, v)) in enumerate(inputs):
        field = (2*first+i, 2*first+j, 4+2*second+l)
        for offset in (0, 4):
            monomial = tuple(sorted(field+(offset+u, offset+2+v)))
            rows[monomial][k] += 1
    return tuple(map(tuple, rows.values()))


def vector_characters():
    # Proper signed permutation acting by e_i -> signs[i] e_perm[i].
    axes = tuple(range(4))
    for perm in permutations(axes):
        for signs in product((-1, 1), repeat=4):
            if prod(signs)*sign(perm) != 1:
                continue
            tr = sum(signs[i] for i in axes if perm[i] == i)
            wedge = hodge = 0
            for i, j in combinations(axes, 2):
                p, q = perm[i], perm[j]
                if {p, q} == {i, j}:
                    wedge += signs[i]*signs[j]*sign((p, q))
                if len({p, q, i, j}) == 4:
                    hodge += signs[i]*signs[j]*sign((p, q, i, j))
            yield tr, F(wedge+hodge, 2), F(wedge-hodge, 2)


def wedge_add(poly, word, value):
    if len(set(word)) == len(word):
        key = tuple(sorted(word))
        poly[key] += sign(word)*value


def append_lambda(poly, j, cinv):
    # Direct operator algebra on the bra. X appends an exterior slot.
    # An adjoint reaching the left bra vanishes.
    out = defaultdict(F)
    for word, value in poly.items():
        wedge_add(out, word+(j,), value)
        for t, l in enumerate(word):
            out[word[:t]+word[t+1:]] -= (-1)**(len(word)-1-t)*cinv[j][l]*value
    return out


def ket_derivative(i, w, a, cinv):
    # Bra polynomial for -X_i W lambda^T A lambda / 2.
    start = defaultdict(F)
    wedge_add(start, (i,)+w, 1)
    out = defaultdict(F)
    for j, k in product(range(len(a)), repeat=2):
        if a[j][k]:
            p = append_lambda(append_lambda(start, j, cinv), k, cinv)
            for word, x in p.items():
                out[word] -= F(a[j][k], 2)*x
    return {w: x for w, x in out.items() if x}


def deleted_terms(i, w, a, cinv):
    # Independently collect the internal terms and the three terms of
    # Deletions (2) before multiplication by the force coefficient.
    dd = times(cinv, a)
    b = times(dd, cinv)
    slots = range(len(a))
    out = defaultdict(F)
    for j, k in product(slots, repeat=2):
        wedge_add(out, (i, j, k)+w, -F(a[j][k], 2))
    wedge_add(out, (i,)+w, F(sum(dd[j][j] for j in slots), 2))
    for j in slots:
        wedge_add(out, (j,)+w, -dd[i][j])
    for pos, l in enumerate(w):
        shorter = w[:pos]+w[pos+1:]
        s = (-1)**pos
        wedge_add(out, shorter, -s*b[i][l])
        for k in slots:
            wedge_add(out, (i, k)+shorter, -s*dd[l][k])
        for pos2 in range(pos+1, len(w)):
            m = w[pos2]
            other = w[:pos]+w[pos+1:pos2]+w[pos2+1:]
            wedge_add(out, (i,)+other, s*(-1)**pos2*b[l][m])
    return {w: x for w, x in out.items() if x}


class CurrentControls(unittest.TestCase):
    def test_proof_versions(self):
        links = 0
        self.assertEqual(len(PINS), 12)
        for filename, digest in PINS.items():
            path = ROOT/filename
            self.assertEqual(blob(path), digest, filename)
            if "_review_dec26.md" in filename:
                proof = filename.replace("_review_dec26.md", "_dec26.md")
                self.assertIn(PINS[proof], path.read_text())
                continue
            data = path.read_text()
            self.assertEqual(data.count("$$") % 2, 0)
            found = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data)
            self.assertGreaterEqual(len(found), 12)
            for target, pin in found:
                self.assertEqual(blob(ROOT/target), pin, (filename, target))
                links += 1
        self.assertEqual(blob(ROOT/"overlap_schedule_breaking_dec26.md"),
                         "0992360b2935d173f30409d694a615f25f76e188")
        self.assertEqual(blob(ROOT/"check_overlap_schedule_breaking_dec26.py"),
                         "d123031627cc6994050cd91dca9c8aba58a9a757")
        print(f"Verified {links} local proof references and two schedule inputs.")

    def test_gauge_equation_as_bra_polynomial(self):
        # Equality on every input ket, even when the vacuum entry is zero.
        n = 4
        cinv = ((0, -1, 0, 0), (1, 0, 0, 0),
                (0, 0, 0, -1), (0, 0, 1, 0))
        a = ((0, 3, 5, -4), (-3, 0, 2, -6),
             (-5, -2, 0, -1), (4, 6, 1, 0))
        self.assertEqual(transpose(a), scale(-1, a))
        self.assertEqual(transpose(cinv), scale(-1, cinv))
        checks = 0
        for length in range(5):
            for w in permutations(range(n), length):
                for i in range(n):
                    self.assertEqual(ket_derivative(i, w, a, cinv),
                                     deleted_terms(i, w, a, cinv))
                    checks += 1
        self.assertEqual(checks, 260)
        # Repeated slots cancel even when deletion terms individually survive.
        for w in ((0, 0), (1, 3, 1), (2, 0, 1, 2)):
            for i in range(n):
                self.assertEqual(deleted_terms(i, w, a, cinv), {})

    def test_internal_deletion_and_charges(self):
        # In Rank (4) move the varied slot to the front, then delete.
        for n in range(8):
            w = tuple(range(1, n+1))
            for i in range(n+2):
                for deleted in range(n+2):
                    direct, rhs = defaultdict(F), defaultdict(F)
                    word = (i,)+w
                    for pos, l in enumerate(word):
                        if l == deleted:
                            wedge_add(direct, word[:pos]+word[pos+1:], -(-1)**pos)
                    if i == deleted:
                        wedge_add(rhs, w, -1)
                    for pos, l in enumerate(w):
                        if l == deleted:
                            wedge_add(rhs, (i,)+w[:pos]+w[pos+1:], (-1)**pos)
                    self.assertEqual(dict(direct), dict(rhs))
            for spins in product((-1, 1), repeat=n):
                for output in (-1, 1):
                    self.assertEqual((sum(spins)+output) % 4 == 0,
                                     sum(spins) % 4 == (-output) % 4)
                    self.assertFalse((sum(spins)+output) % 4 == 0 and
                                     (sum(spins)-output) % 4 == 0)

    def test_grouping_force_and_powers(self):
        k = 65536
        # 2*sqrt(12)<8. This checks one admissible grouped order, exactly.
        self.assertLess(32*(4*k+1)**4 * 511**k, 512**k)
        for bare, slope in product(range(1, 12), (F(1, 3), F(2), F(17, 5))):
            beta = bare+2*slope
            g2 = F(4, bare)
            self.assertEqual(1+g2*slope/2, beta/bare)
            self.assertNotEqual(1+2*slope/beta, beta/bare)
        for degree in (0, 1, 2):
            self.assertEqual(4-degree-(F(11, 2)-degree), -F(3, 2))
        self.assertEqual(F(9, 10)-F(1, 20), F(17, 20))
        self.assertEqual(F(1, 2)-F(3, 2), -1)
        # A raw pair contributes M^(1-2eps) versus M^(-1+2eps).
        for eps in (F(1, 100), F(1, 1000), F(1, 5000)):
            self.assertEqual((-1+2*eps)-(1-2*eps), -2+4*eps)
            self.assertLessEqual(-1+eps/2+F(1, 20), -F(9, 10))
        for t, b in product(range(3, 12, 2), range(1, 200)):
            self.assertGreaterEqual(t*8*b-b, 2*8*b+2)

    def test_arbitrary_mixing_and_extra_rows(self):
        sectors = [free_divergence(i, j) for i, j in product(range(2), repeat=2)]
        ranks = [rank(rows) for rows in sectors]
        self.assertEqual(ranks, [24, 22, 22, 24])
        self.assertEqual(sum(24-n for n in ranks), 4)
        for n in (1, 3, 27):
            # One omitted direction in a toy block. An extra test on it
            # has a small but nonzero value at each finite n.
            a = ((1, 2, 3), (2, 3, 1))
            self.assertEqual(rank(times(transpose(a), a)), 2)
            b = a+((0, 0, F(1, n)),)
            self.assertEqual(rank(times(transpose(b), b)), 3)

    def test_proper_signed_permutations(self):
        chars = list(vector_characters())
        self.assertEqual(len(chars), 192)
        tables = list(transpose(chars))
        inner = lambda u, v: sum(x*y for x, y in zip(u, v, strict=True))/F(len(chars))
        gram = tuple(tuple(inner(u, v) for u in tables) for v in tables)
        self.assertEqual(gram, eye(3))
        # One alternating Weyl pair and one symmetric Weyl pair per chirality,
        # then the two independent derivative inputs.
        v = tables[0]
        kk = [tr*(2+left+right) for tr, left, right in chars]
        self.assertEqual(inner(kk, v), 4)
        full = [m+2*r for m, r in zip(kk, v, strict=True)]
        self.assertEqual(inner(full, v), 6)

    def test_constant_reading_rank(self):
        # In one spin sector choose the four matrix units as vector basis.
        # Raising or lowering Weyl indices is an invertible basis change.
        spin = range(2)
        axes = list(product(spin, repeat=2))
        slots = list(product(spin, spin, axes))
        identity_rows = []
        for u in axes:
            identity_rows.append(coordinates(slots, {(0, 1, u): 1, (1, 0, u): -1}))
        equation_rows = []
        symmetric = []
        for i, dotted in axes:
            terms = {(i, b, (dotted, b)): F(1, 2) for b in spin}
            equation_rows.append(coordinates(slots, terms))
            symmetric.append(tuple(terms.get((a, b, u), 0)+terms.get((b, a, u), 0)
                                   for a, b, u in slots))
        self.assertEqual(rank(identity_rows), 4)
        self.assertEqual(rank(symmetric), 4)
        self.assertEqual(rank(identity_rows+equation_rows), 8)
        self.assertEqual(6*4-2*rank(identity_rows+equation_rows), 8)

    def test_finite_profile_relations_with_seam(self):
        # The link pairing is periodic also on a spin-antiperiodic circle.
        for n in (3, 5, 9, 15):
            z = [F(3*j-1, j+2) for j in range(n)]
            links = [F(j*j+3, n+j) for j in range(n)]
            diff = [(links[j]-links[j-1])/2 for j in range(n)]
            a = sum(z[j]*diff[j] for j in range(n))
            b = sum((z[(j+1) % n]-z[j])*links[j]/2 for j in range(n))
            self.assertEqual(a+b, 0)
            self.assertNotEqual(a-b, 0)
            # Antiperiodic centered difference on the linear current term.
            def grad(v):
                u = [-v[-1], *v, -v[0]]
                return [(u[j+2]-u[j])/2 for j in range(n)]
            self.assertEqual(sum(x*y for x, y in zip(z, grad(links), strict=True)),
                             -sum(x*y for x, y in zip(links, grad(z), strict=True)))

    def test_positive_probe_and_units(self):
        # No positivity of the original finite overlap is needed.
        gram = ((3, 6), (-4, 2))
        herm = scale(F(1, 2), plus(gram, transpose(gram)))
        self.assertEqual(herm, ((3, 1), (1, 2)))
        a0 = F(1, 32)
        ratios = (3, 9, 27)
        cols = (((2, -1), (0, 3)), ((1, 2), (-2, 1)), ((3, 1), (2, 2)))
        a = a0/prod(ratios)
        forward = scale(a0**-4, eye(2))
        reverse = scale(a**4, eye(2))
        for l, m in zip(ratios, cols, strict=True):
            forward = times(forward, scale(l**4, m))
            reverse = times(inverse(m), reverse)
        self.assertEqual(times(reverse, forward), eye(2))
        self.assertNotEqual(times(cols[0], cols[1]), times(cols[1], cols[0]))
        self.assertNotEqual(scale(a**4, times(*(inverse(m) for m in cols))), reverse)
        for i, j in product(range(-3, 4), repeat=2):
            v = ((i,), (j,))
            g = times(transpose(v), gram, v)[0][0]
            self.assertGreaterEqual(g, i*i+j*j)
            if i or j:
                p = scale(F(1, i*i+j*j), times(v, transpose(v)))
                self.assertEqual(times(p, p), p)
                self.assertEqual(times(p, v), v)
                self.assertEqual(transpose(p), p)

    def test_local_ordered_lifts(self):
        # Local (6)-(9), one coordinate each of weights 3, 4 and the
        # first profile derivative of weight 3. The weight-4 column can
        # reach either other coordinate, but the profile cannot lower.
        ratios = (3, 5, 7, 9)
        q = len(ratios)
        a = [((l, F(2-j, l), 0), (0, 1, 0), (0, F(j+1, l), F(l+1, l)))
             for j, l in enumerate(ratios)]
        self.assertNotEqual(times(*a), times(*reversed(a)))
        z = [((j+1,), (1-2*j,), (j*j-3,)) for j in range(q)]
        c = [None]*q+[((5,), (1,), (-7,))]
        for j in reversed(range(q)):
            c[j] = plus(times(a[j], c[j+1]), z[j])

        def lift(s, i):
            return times(eye(3), *[inverse(m) for m in reversed(a[i:s])])

        v = times(*a, c[q])
        for j in range(q):
            v = plus(v, times(eye(3), *a[:j], z[j]))
        self.assertEqual(v, c[0])
        for s in range(q+1):
            diff = plus(c[s], scale(-1, times(lift(s, 0), v)))
            rhs = ((0,), (0,), (0,))
            for i in range(s):
                self.assertEqual(times(lift(s, i), *a[i:s]), eye(3))
                rhs = plus(rhs, scale(-1, times(lift(s, i), z[i])))
            self.assertEqual(diff, rhs)
            if s >= 2:
                wrong = times(*(inverse(m) for m in a[:s]), v)
                self.assertNotEqual(wrong, times(lift(s, 0), v))

    def test_local_powers_and_mixed_tails(self):
        eps = F(1, 100)
        self.assertEqual(2*F(29, 10)-4, F(9, 5))
        self.assertLess(-F(3, 8)+eps, -F(1, 3))
        for w in (3, F(7, 2)):
            p = 1-F(1, 2)+eps+w-4+eps
            self.assertEqual(p, w-F(7, 2)+2*eps)
            self.assertLessEqual(4-(w+F(1, 2)+1)+F(1, 8), -F(3, 8))
            self.assertLessEqual(w+F(1, 2)-4+eps, eps)
            for eta in (F(1, 3), F(9, 5)):
                self.assertLess(p+eps-eta, -F(1, 4))
        # Clear fractional exponents by taking M_s=m_s^30. Check the
        # summation identity for both scalar and nonscalar weights,
        # with nonconstant refinement and arbitrary rational tail.
        m = [1, 3, 15, 105, 315, 1575]
        for n in (87, 10):
            for r, q in combinations(range(len(m)), 2):
                tail = [F(1, 2**(200*s+1)) for s in range(len(m))]
                left = sum(m[s]**120*F(m[s], m[q])**n*tail[s]
                           for s in range(r, q))
                right = sum(m[s]**(120+n)*tail[s] for s in range(r, q))
                self.assertEqual(left*m[q]**n, right)
                self.assertGreater(sum(m[s]**(120+n)*tail[s]
                                       for s in range(r, len(m))), right)

    def test_source_order_and_scalar_subtraction(self):
        # Expanding a pair source in the place of a block changes no
        # exterior sign on the remaining odd slots, before or after it.
        for n in range(6):
            for spectators in product((0, 1), repeat=n):
                for inner in (0, 1):
                    pair = (1, inner)
                    parity = (1+inner) % 2
                    self.assertEqual((sum(spectators)+sum(pair)) % 2,
                                     (sum(spectators)+parity) % 2)
                    for k in range(n+1):
                        crossed = sum(spectators[:k])
                        expanded = prod((-1)**(p*crossed) for p in pair)
                        self.assertEqual(expanded, (-1)**(parity*crossed))
                    # Two single odd actions with an even central input.
                    first = sign((1, 0))*sign((1, 0))
                    second = -sign((1, 0))*first
                    self.assertEqual((first, second), (1, 1))
                    self.assertEqual((-1)**(2*sum(spectators)), 1)
        for a, aw, w, z in product((-2, 0, F(1, 3), 7), repeat=4):
            self.assertEqual((aw-z*w)-(a-z)*w, aw-a*w)
        # Curl improvements in two flux tests vanish for any Hessian.
        for i, j in combinations(range(4), 2):
            for u, v in combinations_with_replacement(range(4), 2):
                self.assertEqual(sum(((x, y) == (i, j))-((x, y) == (j, i))
                                     for x, y in product(range(4), repeat=2)
                                     if sorted((x, y)) == [u, v]), 0)

    def test_derivative_probes_and_normalization(self):
        # The nonzero cross constants are factored out of each row.
        r = F(1, 2)
        derivative = -6*r*r**-8
        self.assertEqual(derivative, -768)
        slots = list(product(range(2), range(4)))
        gram = tuple(tuple(derivative*int(i != j and u == v)
                           for j, v in slots) for i, u in slots)
        self.assertEqual(rank(gram), 8)
        self.assertEqual(times(gram, gram), scale(derivative**2, eye(8)))
        # Changes of the two scalar coordinates and of the probe rows.
        u3 = ((2, -5), (1, 3))
        self.assertNotEqual(u3, transpose(u3))
        rotate = tuple(tuple(u3[i][j]*int(u == v) for j, v in slots)
                       for i, u in slots)
        measured = times(transpose(rotate), gram, rotate)
        self.assertEqual(rank(measured), 8)
        for n in (2, 9, 29):
            # Exact finite shell systems, with a nonzero correction.
            shells = plus(measured, scale(F(1, n), eye(8)))
            cd = ((1, F(2, n)), (F(-3, n), 1+F(1, n)))
            for i, u in slots:
                coeff = tuple((cd[j][i]*int(u == v),) for j, v in slots)
                vals = times(shells, coeff)
                self.assertEqual(times(inverse(shells), vals), coeff)
        u7 = ((1, 3, -1), (0, 2, 5), (0, 0, 3))
        q1 = ((1, 2), (-4, 0), (3, 1))
        probe = ((1, 3, -1), (-2, 1, 0), (3, 1, 2))
        for modulus in (F(1, 5), F(1), F(7, 3)):
            raw = modulus**2
            q2 = scale(1/modulus, times(u7, q1, inverse(u3)))
            # Moving the reflected probe to the front gives a minus
            # on both sides. Solve for the whole map from the readings.
            readings = scale(-1/modulus, times(probe, u7, q1))
            self.assertEqual(times(inverse(scale(-1, probe)), readings, inverse(u3)), q2)
            self.assertEqual(times(q2, u3), scale(1/modulus, times(u7, q1)))
            for x, y, den in ((1, 0, 1), (0, 1, 1), (3, -4, 5), (-5, 12, 13)):
                self.assertEqual(raw*F(x*x+y*y, den**2)/modulus**2, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
