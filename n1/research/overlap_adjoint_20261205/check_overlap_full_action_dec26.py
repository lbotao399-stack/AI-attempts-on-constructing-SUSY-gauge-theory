"""Finite checks of the completed polynomial Ward and spacetime identities.

Run python3 -I -B -W error check_overlap_full_action_dec26.py.
The exterior and matrix primitives are those of the pinned microscopic test.
Only finite identities and references are checked. These tests cannot certify
the analytic bounds, limits, physical completeness or a spectral gap.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha1
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_full_action_angular_dec26.md": "c8fba3ce8c9d555f1e94685377ab3d878ab79918",
    "overlap_full_action_angular_review_dec26.md": "b1749f3aebfec26c57a0ad91916480e58ff2405c",
    "overlap_full_action_averaging_dec26.md": "e10906b305aa1300233302096970da6d07cef745",
    "overlap_full_action_averaging_review_dec26.md": "8301ae7225c327127fa4ad9dc8e9635e5f0b2df4",
    "overlap_full_action_cone_dec26.md": "bcb145815c642316efb7af87b585df84a3adaf51",
    "overlap_full_action_cone_review_dec26.md": "55f1cc5fa374e18e8ac570e41c81a69843bfd740",
    "overlap_full_action_contacts_dec26.md": "8bfeb1bac0f827d795692e19a75b7237e6197959",
    "overlap_full_action_contacts_review_dec26.md": "0201fb21150f0fad9d8439b03c2fbc4165a5f069",
    "overlap_full_action_covariance_dec26.md": "1557853631869268666bd7bf68d3ff42cfce6106",
    "overlap_full_action_covariance_review_dec26.md": "6313dedfe19b9abc43161c641a130dc9c570ff9c",
    "overlap_full_action_fields_dec26.md": "ba569a56e10b303433ddcf7913b4a5b994c8d2b9",
    "overlap_full_action_fields_review_dec26.md": "36871b44a3e605b83dd4de9fd44cbf49561e312c",
    "overlap_full_action_flux_dec26.md": "9316e4b64ba9e0dbcae94c8efed73b8657c4bad3",
    "overlap_full_action_flux_review_dec26.md": "c2a87051039262e946863fcb1448a5874397bf30",
    "overlap_full_action_lorentz_dec26.md": "3e5bd0792d09db3db8eb099817aa2d5e602147a3",
    "overlap_full_action_lorentz_review_dec26.md": "492d4dc494cc645e9bb1868411ca35199ac16dd9",
    "overlap_full_action_orders_dec26.md": "5abf7d1955d0baebcec3ca7903501f2fb9090f2a",
    "overlap_full_action_orders_review_dec26.md": "27db87427178cb095372537570896353284f6a63",
    "overlap_full_action_outer_dec26.md": "f6e016a76ac6be44a09e20404bb25294e8abe6dc",
    "overlap_full_action_outer_review_dec26.md": "a7cb83826a388b9a1681ccf5088862c89009950f",
    "overlap_full_action_pair_dec26.md": "e4f397474e36df99d9ca7162955a1160ef5e2816",
    "overlap_full_action_pair_review_dec26.md": "78e708f71a5ae03cdb04baf7d6d8d992c4854baf",
    "overlap_full_action_projection_dec26.md": "477ac56aa43fbedf84ab6a8dc4b367103c7b766b",
    "overlap_full_action_projection_review_dec26.md": "29b9bf065d7e4ab81410f43e68c113f1821adfc3",
    "overlap_full_action_return_dec26.md": "b6feb990635d49475411435d7399f062e56ea721",
    "overlap_full_action_return_review_dec26.md": "ab58a5e1cc32ba5a97149a8d67b0175b6c70dea4",
    "overlap_full_action_rows_dec26.md": "7806c08a6dffa6b42b490cb3f493af8e09f7590b",
    "overlap_full_action_rows_review_dec26.md": "f387f16ad04ad3199806ae9b09a8ca06441281a7",
    "overlap_full_action_selection_dec26.md": "c47c278f5e4a4b6394f08b686e5bd419a4420732",
    "overlap_full_action_selection_review_dec26.md": "b04f859c975efed1da2fbc87c9722aecd1aba679",
    "overlap_full_action_spacetime_dec26.md": "96ff6408c49d9aea6939e35f77c443f345327355",
    "overlap_full_action_spacetime_review_dec26.md": "f62b9eccaf4498eb516c9b8788dd3a2750d1a315",
    "overlap_full_action_ward_dec26.md": "607f2d52319db1f4cb2e03dc23d88e2f89852852",
    "overlap_full_action_ward_review_dec26.md": "2e688b217e961de90634179753907abc92b081d2",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


BASE = ROOT/"check_overlap_microscopic_marks_dec26.py"
if blob(BASE) != "04f1a27ec11cecd99e46f902e0acb86c1ab9c626":
    raise ValueError("unexpected exterior primitives")
lib = runpy.run_path(str(BASE))
(sign, transpose, mm, eye, add, scale, gen, wedge, exp_nil, left) = (
    lib[k] for k in "sign transpose mm eye add scale gen wedge exp_nil left".split()
)


def subsets(items, start=1):
    for k in range(start, len(items)+1):
        yield from combinations(items, k)


def partitions(items):
    """In order of least elements with internal order preserved."""
    if not items:
        yield ()
        return
    for extra in subsets(items[1:], 0):
        for rest in partitions(tuple(i for i in items[1:] if i not in extra)):
            yield ((items[0],)+extra,)+rest


def order_sign(order, bits):
    return sign(tuple(i for i in order if bits[i]))


def vadd(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def vmul(x, vec):
    return tuple(x*y for y in vec)


def mv(mat, vec):
    return tuple(sum(x*y for x, y in zip(row, vec, strict=True)) for row in mat)


def madd(*mats):
    return tuple(vadd(*rows) for rows in zip(*mats, strict=True))


def mscale(x, mat):
    return tuple(vmul(x, row) for row in mat)


def normal(i, block, weights):
    total = sum(weights[j] for j in block)
    return tuple(int(j == i)-int(j in block)*F(weights[i], total)
                 for j in range(len(weights)))


def log_nil(poly):
    if poly.get((), 0) != 1:
        raise ValueError("unit required")
    part = add(poly, {(): -1})
    out, term, k = {}, part, 1
    while term:
        out = add(out, scale(F((-1)**(k+1), k), term))
        term, k = wedge(term, part), k+1
    return out


def determinant(mat):
    return sum(sign(p)*prod(mat[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(mat))))


class Checks(unittest.TestCase):
    def test_evidence(self):
        count = 0
        self.assertEqual(len(PINS), 34)
        for filename, digest in PINS.items():
            self.assertEqual(blob(ROOT/filename), digest, filename)
            data = (ROOT/filename).read_text()
            self.assertEqual(data.count("$$") % 2, 0, filename)
            if "_review_dec26" in filename:
                self.assertIn(PINS[filename.replace("_review_dec26", "_dec26")], data)
                self.assertIn("ACCEPT", data)
                continue
            self.assertIn("693327be07b624cd7c98344da10f6c6bab533fbb", data)
            found = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data)
            self.assertGreaterEqual(len(found), 8, filename)
            for target, pin in found:
                self.assertEqual(blob(ROOT/target), pin, (filename, target))
                count += 1
        print(f"Matched {count} proof inputs and {len(PINS)} proof and review pins.")

    def test_filtration_and_powers(self):
        # Columns in Return can only move to a lower or equal total top.
        for parity in (0, 1):
            labels = [(F(d)+F(parity, 2), j) for d in range(3, 8) for j in range(8-d)]
            maps = []
            for ratio in (3, 9, 27):
                maps.append(tuple(tuple(
                    F((i+2)*(k+3), ratio**int(2*(d+j)))
                    if j <= h and b+h <= d+j else F(0)
                    for k, (d, j) in enumerate(labels))
                    for i, (b, h) in enumerate(labels)))
            for bound in {d+j for d, j in labels}:
                proj = tuple(tuple(int(i == k and d+j >= bound)
                                   for k in range(len(labels)))
                             for i, (d, j) in enumerate(labels))
                self.assertEqual(mm(proj, *maps), mm(proj, maps[0], proj, maps[1], proj, maps[2], proj))
        eps = F(1, 100)
        self.assertLess(-1+F(11, 2)*eps, -F(9, 10))
        for top in (F(k, 2) for k in range(-10, 25)):
            for low in (F(3), F(7, 2)):
                self.assertLessEqual(4-max(top+1, low)+top-4+F(1, 20)+F(1, 20), -F(9, 10))
            for i in range(8):
                for s in range(i+1, 10):
                    lhs = (s-i)*(top-4+eps)+(13-i)*(3-top+eps)
                    rhs = (13-s)*(3-top+eps)+(s-i)*(-1+2*eps)
                    self.assertEqual(lhs, rhs)
        self.assertEqual(-F(9, 10)+F(1, 20), -F(17, 20))

    def test_two_deletions_in_exponent(self):
        # The first four slots stand for sources. Different pairs can share
        # a field slot in S. The repeated sources still square to zero.
        exponent = {(0, 4): 3, (1, 5): -2, (2, 6): 1, (3, 7): 2,
                    (0, 1, 5, 7): 4, (1, 3): -2, (0, 2, 4, 5): 1}
        z = exp_nil(exponent)
        failures = 0
        for l, m in permutations(range(4, 8), 2):
            for pref in (wedge(), gen(8), wedge(gen(8), gen(9))):
                pure = left(l, left(m, exponent))
                cross = wedge(left(l, exponent), left(m, exponent))
                lhs = wedge(pref, left(l, left(m, z)))
                rhs = wedge(pref, add(pure, cross), z)
                self.assertEqual(lhs, rhs)
                failures += lhs != wedge(pref, add(pure, scale(F(1, 2), cross)), z)
        self.assertEqual(failures, 36)

    def test_row_sign_after_stripping(self):
        # A field coefficient of even parity is given two letters,
        # a coefficient of odd parity one. Delete its first letter.
        for n in range(2, 6):
            labels = tuple(range(n))
            for bits in product(range(2), repeat=n):
                for a in subsets(labels):
                    b = tuple(i for i in labels if i not in a)
                    if not b:
                        continue
                    sa, sb = (tuple(i for i in t if bits[i]) for t in (a, b))
                    pa, pb = len(sa) % 2, len(sb) % 2
                    ca = (10,) if pa else (10, 11)
                    cb = (12,) if pb else (12, 13)
                    for p in range(2):
                        pref = gen(8) if p else wedge()
                        term = wedge(pref, left(10, {sa+ca: 1}), left(12, {sb+cb: 1}))
                        value, = term.values()
                        stripped = value*(-1)**(p*(pa+pb))
                        self.assertEqual(stripped, sign(sa+sb)*(-1)**(pa*pb+pa))

    def test_cell_average_including_new_slot(self):
        x, y, g = (wedge(gen(i), gen(i+1)) for i in (0, 2, 4))
        invariant = add(x, scale(-4, y), scale(3, wedge(g, y)))
        offsets = [add(scale(t, x), scale(t+1, y), scale(t*t-1, g),
                       scale(-t, wedge(g, x))) for t in (-1, 0, 1)]
        avg = lambda ps: scale(F(1, 3), add(*ps))
        values = [exp_nil(add(invariant, scale(-1, off))) for off in offsets]
        meanlog = avg([log_nil(z) for z in values])
        corrected = exp_nil(meanlog)
        for off, z in zip(offsets, values, strict=True):
            diff = add(off, scale(-1, avg(offsets)))
            self.assertEqual(diff, add(meanlog, scale(-1, log_nil(z))))
            self.assertEqual(corrected, wedge(exp_nil(diff), z))
        self.assertNotEqual(corrected, avg(values))
        self.assertNotEqual(left(4, corrected), left(4, avg(values)))

    def test_projection_at_every_level(self):
        # First two coordinates are readings. A third coordinate
        # feeds both and has zero readings. The maps do not commute.
        n = 7
        maps = [((1, i+2, -3), (0, i+1, 2*i), (0, 0, F(1, 3))) for i in range(n)]
        inverse = [((1, F(-i-2, i+1)), (0, F(1, i+1))) for i in range(n)]
        u = (F(2), F(-1), F(7, 2))
        z, rem = {n: u[:2]}, {n: (0, 0, u[2])}
        for i in reversed(range(n)):
            a = mv(maps[i], rem[i+1])
            z[i], rem[i] = a[:2], (0, 0, a[2])

        def lift(i, j):
            return mv(mm(eye(2), *reversed(inverse[i:j])), z[i])

        w = vadd(*(lift(i, n) for i in range(n+1)))
        value = vadd(u, vmul(-1, w+(0,)))
        for s in reversed(range(n+1)):
            low = vadd((0, 0), *(lift(i, s) for i in range(s)))
            self.assertEqual(value, vadd(rem[s], vmul(-1, low+(0,))))
            if s:
                value = mv(maps[s-1], value)
        # A large null in physical coordinates cancels upon lifting
        # with the measured component. Only their difference is raw.
        for m in (3, 9, 81, 729):
            mat = ((1, m), (0, m))
            raw, u = (2, 1), (0, 1)
            nullraw = vadd(raw, vmul(-1, mv(mat, u)))
            null = mv(((1, -1), (0, F(1, m))), nullraw)
            self.assertEqual(mv(mat, null), nullraw)
            self.assertLessEqual(max(map(abs, nullraw)), m)

    def test_nested_normal_directions_and_zero_root(self):
        for n in range(1, 7):
            whole = tuple(range(n))
            for weights in ((1,)*n, tuple(range(1, n+1)), tuple(3**i for i in whole)):
                common = tuple(F(m, sum(weights)) for m in weights)
                outer = [normal(i, whole, weights) for i in whole]
                self.assertEqual(vadd(*outer), (0,)*n)
                self.assertEqual(mv(outer, common), (0,)*n)
                # The divergence address has no share of the common point.
                allweights = (0,)+weights
                self.assertEqual(normal(0, tuple(range(n+1)), allweights), (1,)+(0,)*n)
                for i in whole:
                    row = normal(i+1, tuple(range(n+1)), allweights)
                    self.assertEqual(row, (-common[i],)+outer[i])
                    for j in whole:
                        rel = vadd(eye(n)[j], vmul(-1, common))
                        self.assertEqual(mv(outer, rel)[i], int(i == j)-common[i])
                for a in subsets(whole):
                    mass = sum(weights[i] for i in a)
                    lift = vadd(*(outer[i] for i in a))
                    self.assertEqual(lift, tuple(int(j in a)-F(mass, sum(weights)) for j in whole))
                    for i in a:
                        self.assertEqual(vadd(outer[i], vmul(-F(weights[i], mass), lift)),
                                         normal(i, a, weights))
                    # Two composed jets, evaluated on an exponential test
                    # by their polynomial symbols with no derivative loss.
                    freq = tuple(2*j*j-3*j+4 for j in whole)
                    for i in a:
                        inner = mv([normal(i, a, weights)], freq)[0]
                        total = sum(freq[j] for j in a)
                        after = total-F(mass, sum(weights))*sum(freq)
                        self.assertEqual(inner**2*after**3,
                                         (mv(outer, freq)[i]-F(weights[i], mass)*after)**2
                                         *mv([lift], freq)[0]**3)

    def test_finite_detection_and_absorption(self):
        # Each normal coefficient is read separately by divided monomials.
        # The columns are two uncentered fields and a scalar.
        p = ((2, -1, 1), (3, 1, 2), (-1, 4, 1))
        self.assertNotEqual(determinant(p), 0)
        for degree in range(5):
            jets = tuple((i, j) for i in range(degree+1) for j in range(degree+1-i))
            for alpha in jets:
                for beta in jets:
                    diag = prod(F(factorial(i), factorial(j))*int(i == j)
                                for i, j in zip(alpha, beta, strict=True))
                    self.assertEqual(diag, int(alpha == beta))
            for m in (5, 8, 31):
                err = ((F(1, m), 0, 0), (0, F(-1, m), 0), (0, 0, F(1, m**2)))
                pt = mm(p, madd(eye(3), err))
                self.assertGreaterEqual(abs(determinant(pt)), abs(determinant(p))*F(1, 2))
                for u in product((-2, 0, 4), repeat=3):
                    read = mv(madd(eye(3), err), u)
                    self.assertLessEqual(max(map(abs, u)), 2*max(map(abs, read)))

    def test_two_null_and_two_odd_actions(self):
        # Work in original orders [n1,n2,I] and [I]. Move live slots
        # by adjacent graded swaps, including an inner numerical sink.
        def front(order, bits, chosen):
            arr = list(order)
            phase = 1
            for j, slot in enumerate(chosen):
                pos = arr.index(slot)
                while pos > j:
                    x, y = arr[pos-1:pos+1]
                    phase *= (-1)**(bits[x]*bits[y])
                    arr[pos-1:pos+1] = y, x
                    pos -= 1
            return phase, tuple(arr)

        checked = Counter()
        for n in range(1, 6):
            seq = tuple(range(2, n+2))
            for parity in product(range(2), repeat=n):
                for b in subsets(seq):
                    ra = tuple(i for i in seq if i not in b)
                    for p, q in product(range(2), repeat=2):
                        bits = dict(enumerate((p, q)+parity))
                        s, order = front((0, 1)+seq, bits, (0,)+b)
                        bits[-1] = (p+sum(bits[i] for i in b)) % 2
                        t, order = front((-1,)+order[1+len(b):], bits, (1,))
                        self.assertEqual(s*t, (-1)**(p*q)*order_sign(b+ra, bits))
                        self.assertEqual(order, (1, -1)+ra)
                        checked["null"] += 1
                    for a in subsets(ra):
                        bits = {i: parity[i-2] for i in seq}
                        for chosen, tag in ((a, -1), (b, -2)):
                            bits[tag] = (1+sum(bits[i] for i in chosen)) % 2

                        def act(first, second, x, y):
                            s, order = front(seq, bits, first)
                            t, order = front((x,)+order[len(first):], bits, second)
                            r, order = front((y,)+order[len(second):], bits, (-1, -2))
                            return s*t*r, order

                        s, leftorder = act(b, a, -2, -1)
                        t, rightorder = act(a, b, -1, -2)
                        self.assertEqual((s, leftorder), (-t, rightorder))
                        checked["disjoint"] += 1
                        if not (bits[-1] or bits[-2]):
                            checked["both numbers"] += 1
        self.assertGreater(checked["both numbers"], 0)
        self.assertGreater(checked["disjoint"], 1000)
        self.assertGreater(checked["null"], 1000)
        print("Checked signs", dict(checked))

    def test_reduction_paths_by_final_partition(self):
        # A slot is the set of positions it has consumed. Its status is
        # null, ordinary or terminal numerical. Only a singleton can be null.
        @cache
        def count(live, sinks, nulls):
            if not nulls:
                return Counter({tuple(sorted(live+sinks)): 1})
            root, *tail = nulls
            others = tuple(t for t in live if t != (root,))
            answer = Counter()
            for chosen in subsets(others):
                merged = tuple(sorted((root,)+sum(chosen, ())))
                keep = tuple(t for t in others if t not in chosen)
                missing = tuple(i for i in tail if i not in merged)
                answer.update(count(tuple(sorted(keep+(merged,))), sinks, missing))
                # In the all-even model each merger can also give a scalar.
                answer.update(count(keep, tuple(sorted(sinks+(merged,))), missing))
            return answer

        total = 0
        for n in range(1, 7):
            seq = tuple(range(n))
            cells = tuple(partitions(seq))
            for nulls in subsets(seq, 0):
                for priority in {nulls, nulls[::-1]}:
                    direct = count(tuple((i,) for i in seq), (), priority)
                    for pi in cells:
                        multiplicity = prod(count(tuple((i,) for i in a), (),
                                                  tuple(j for j in priority if j in a))[(a,)]
                                            for a in pi)
                        self.assertEqual(direct[pi], multiplicity)
                    total += sum(direct.values())
        self.assertGreater(total, 100000)
        print("Compared direct and partitioned terms", total)
        count.cache_clear()

    def test_partition_change_and_inverse_on_both_sides(self):
        # Local output at a slot of multiplicity m, with a terminal
        # scalar option. Numerical blocks can only be left alone.
        @cache
        def coeff(word):
            if len(word) == 1:
                return F(1), F(0)
            return F(sum(word)**2+len(word), 7), F(1-prod(word), 3)

        def compose(z, y, word, omit_single=False):
            ordinary = scalar = F(0)
            for pi in partitions(tuple(range(len(word)))):
                if omit_single and len(pi) == 1:
                    continue
                coarse = tuple(sum(word[i] for i in a) for a in pi)
                inner = [y(tuple(word[i] for i in a)) for a in pi]
                weight = prod(t[0] for t in inner)
                field, value = z(coarse)
                ordinary += weight*field
                scalar += weight*value
                if len(pi) == 1:
                    scalar += inner[0][1]
            return ordinary, scalar

        @cache
        def inv(word):
            if len(word) == 1:
                return 1, 0
            return vmul(-1, compose(coeff, inv, word, True))

        for n in range(1, 6):
            for seq in product((1, 2), repeat=n):
                for z, y in ((inv, coeff), (coeff, inv)):
                    self.assertEqual(compose(z, y, seq), (int(n == 1), 0))

    def test_rotation_correction_right_action(self):
        # Noncommuting rotations and field coefficients mapping a vector
        # to a vector or an invariant scalar. Start from the finite defect
        # of an arbitrary, deliberately noncovariant local map.
        group = []
        for p in permutations(range(3)):
            for s in product((-1, 1), repeat=3):
                if sign(p)*prod(s) == 1:
                    group.append(tuple(vmul(s[i], eye(3)[j]) for i, j in enumerate(p)))
        self.assertEqual(len(group), 24)
        for output in (1, 3):
            raw = ((1, -1, 4), (7, 3, -4), (1, 2, 2))[:output]

            def rho(g, x):
                return mm(eye(1) if output == 1 else transpose(g), x, g)

            j = {g: madd(rho(g, raw), mscale(-1, raw)) for g in group}
            correction = mscale(F(1, len(group)), madd(*j.values()))
            fixed = madd(raw, correction)
            self.assertNotEqual(fixed, raw)
            for g in group:
                self.assertEqual(fixed, rho(g, fixed))
                for h in group:
                    self.assertEqual(j[mm(g, h)], madd(j[h], rho(h, j[g])))
            self.assertTrue(any(j[mm(g, h)] != madd(j[g], rho(g, j[h]))
                                for g, h in product(group, repeat=2)))

    def test_polarization_and_radius(self):
        # For a homogeneous monomial the coefficient of t_1 ... t_l
        # divided by l! is its polarization on the chosen basis list.
        for l in range(1, 9):
            self.assertLessEqual(factorial(2*l), 4**l*factorial(l)**2)
            for k in range(l+1):
                for m in range(l+1):
                    total = sum(prod(s)*sum(s[:m])**k*sum(s[m:])**(l-k)
                                for s in product((-1, 1), repeat=l))
                    self.assertEqual(F(total, 2**l*factorial(l)), F(int(k == m), comb(l, k)))
        # Even spectral Taylor terms for a signed one-axis generator.
        for l in range(8):
            for q in (F(-4), F(-1, 2), F(0), F(5)):
                lower = q**(2*l)/factorial(2*l)
                mean = sum(q**(2*k)/factorial(2*k) for k in range(l+4))
                self.assertGreaterEqual(mean, lower)

    def test_charge_rows_at_timelike_and_null_momenta(self):
        # Two CAR annihilators in occupation order 00,10,01,11.
        lower = (((0, 1, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 0)),
                 ((0, 0, 1, 0), (0, 0, 0, -1), (0, 0, 0, 0), (0, 0, 0, 0)))
        # Complex integer arithmetic stays in the exactly represented range.
        for v, h, p in ((((4, 0), (2+2j, 2)), 7, (4, 4, 1)),
                        (((2, 0), (2j, 0)), 2, (0, 2, 0)),
                        (((0, 0), (0, 0)), 0, (0, 0, 0))):
            q = tuple(madd(mscale(row[0], lower[0]), mscale(row[1], lower[1])) for row in v)
            adj = tuple(tuple(tuple(z.conjugate() for z in row)
                              for row in transpose(m)) for m in q)
            x, y, z = p
            block = ((h+z, x-1j*y), (x+1j*y, h-z))
            self.assertGreaterEqual(h*h, x*x+y*y+z*z)
            for i, j in product(range(2), repeat=2):
                self.assertEqual(madd(mm(q[i], q[j]), mm(q[j], q[i])), mscale(0, eye(4)))
                mixed = madd(mm(q[i], adj[j]), mm(adj[j], q[i]))
                self.assertEqual(mixed, mscale(2*block[i][j], eye(4)))
                if h and i == j:
                    self.assertNotEqual(mixed, mscale(-2*block[i][j], eye(4)))

    def test_boost_sign_and_semigroup(self):
        # Coordinates are (-i t, x_parallel). R_{-i beta} gives
        # (C t+S x_parallel, S t+C x_parallel) on real translations.
        def boost(a):
            c, s = (a+1/a)/2, (a-1/a)/2
            return ((c, s), (s, c))

        metric = ((1, 0), (0, -1))
        points = (F(1, 4), F(2, 3), F(1), F(3, 2), F(7))
        for a in points:
            mat = boost(a)
            self.assertEqual(mm(transpose(mat), metric, mat), metric)
            self.assertEqual(mm(metric, mat, metric), boost(1/a))
            for b in points:
                self.assertEqual(mm(mat, boost(b)), boost(a*b))
            c, s = mat[0]
            for h in range(6):
                for p in range(-h, h+1):
                    energy, momentum = mv(boost(1/a), (h, p))
                    self.assertEqual(energy, c*h-s*p)
                    self.assertEqual(momentum, c*p-s*h)
                    self.assertGreaterEqual(energy, min(a, 1/a)*h)
                    self.assertGreaterEqual(energy, abs(momentum))
                    for t, x in product((-2, 3), repeat=2):
                        time, space = mv(mat, (t, x))
                        self.assertEqual(time*h-space*p, t*energy-x*momentum)

    def test_two_orthogonal_reflections(self):
        # Coordinate e3 is common to both half turns. The two other
        # normals lie in the first two-plane at a rational angle.
        def reflection(q):
            return tuple(tuple(F(i == j)-2*x*y for j, y in enumerate(q))
                         for i, x in enumerate(q))

        third = reflection((0, 0, 1))
        first = reflection((1, 0, 0))
        for u in map(F, range(-7, 8)):
            a, b = (1-u*u)/(1+u*u), 2*u/(1+u*u)
            second = reflection((a, b, 0))
            self.assertEqual(mm(third, second), mm(second, third))
            self.assertEqual(mm(second, third, first, third),
                             ((a*a-b*b, -2*a*b, 0), (2*a*b, a*a-b*b, 0), (0, 0, 1)))
            self.assertEqual(mm(second, second), eye(3))
            r = mm(second, third)
            self.assertEqual(mm(second, madd(eye(3), mscale(-1, r))),
                             mscale(-1, mm(third, madd(eye(3), mscale(-1, r)))))


if __name__ == "__main__":
    unittest.main(verbosity=2)
