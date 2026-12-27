"""Exact finite checks for the two overlapping current marks.

Run python3 -I -B -W error check_overlap_coincident_marks_dec26.py.
The pinned microscopic checker supplies rational exterior primitives.
These checks concern finite algebra and counting. They do not verify
the analytic input, limits, the local Ward identity or any spectral gap.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re
import runpy
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_coincident_marks_amplitudes_dec26.md": "b5259b2528e7d2dc58d7c881d8e7f6a835636a36",
    "overlap_coincident_marks_amplitudes_review_dec26.md": "73b29b0b77caf2ee7361aa5478d7b2b57c5cd9c3",
    "overlap_coincident_marks_cover_dec26.md": "87856cdc0193ef70861945142f15425da0555f2b",
    "overlap_coincident_marks_cover_review_dec26.md": "931ea7e49d49e0519b5c82e3b6e920f1b5b580fd",
    "overlap_coincident_marks_inverse_dec26.md": "c80f15c18716c5aa5ebd862ab497ebd919be5bea",
    "overlap_coincident_marks_inverse_review_dec26.md": "1d5a45d32131811ea3ebfc3391ce3ac0051413af",
    "overlap_coincident_marks_joint_dec26.md": "a3348140cdf037f67baf19cd973978ded77665be",
    "overlap_coincident_marks_joint_review_dec26.md": "47e5108b609d160cd1f5920046d5e1cdea2aa53a",
    "overlap_coincident_marks_legendre_dec26.md": "7d81af69a0cf64755edfd1d10f6c5cbc408ddd6c",
    "overlap_coincident_marks_legendre_review_dec26.md": "6d52460ffa00ab29a1d0ef32129e981ac863ecea",
    "overlap_coincident_marks_local_dec26.md": "63265d27875b070485be750f12df15deb2480396",
    "overlap_coincident_marks_local_review_dec26.md": "d5b09b1e0147a75cf9cbba0478ea58224ea11f1a",
    "overlap_coincident_marks_parity_dec26.md": "031cd21201bac627da50c66b3fc2b1c3a1cf8966",
    "overlap_coincident_marks_parity_review_dec26.md": "c8630188cbb1fba31f03952ab2cdaf423f28416c",
    "overlap_coincident_marks_passage_dec26.md": "07ba6c3577f121e5e19d18a2696a878d1976f1ef",
    "overlap_coincident_marks_passage_review_dec26.md": "907ccfa7342b0e7128f42ea59504a7711d9bbd61",
    "overlap_coincident_marks_probes_dec26.md": "2d4b951246160c7775e13452f5ff34a7405d85ea",
    "overlap_coincident_marks_probes_review_dec26.md": "56d35ee2c02c545f858f2d9a5a4253b90b905b3c",
    "overlap_coincident_marks_short_dec26.md": "0b96b8700d3fddc70fd4a95ace221cf8b8d4e113",
    "overlap_coincident_marks_short_review_dec26.md": "43ddc01352a7024547d17b97b3f3633e091f15d7",
    "overlap_coincident_marks_source_dec26.md": "4a7b02bd999b354ad9bae84ba4b2abece8858b4b",
    "overlap_coincident_marks_source_review_dec26.md": "52c0643111893443fd77428c5c7f54797a8e9b4c",
    "overlap_coincident_marks_squares_dec26.md": "31f226116b807d4c9c47e16294f860d50a0b0911",
    "overlap_coincident_marks_squares_review_dec26.md": "940e4524f7df0987cdc188d65fbf3195891d4478",
    "overlap_coincident_marks_variation_dec26.md": "160edd862a88a456cf51389ea0c8aa5386b84e91",
    "overlap_coincident_marks_variation_review_dec26.md": "a010dbc53eebff3839662268727d6e8ff98c236d",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


BASE = ROOT/"check_overlap_microscopic_marks_dec26.py"
if blob(BASE) != "04f1a27ec11cecd99e46f902e0acb86c1ab9c626":
    raise ValueError("unexpected exterior primitive revision")
lib = runpy.run_path(str(BASE))
(sign, sets, transpose, mm, eye, add, scale, gen, wedge, exp_nil,
 replace, left, plus, matvec, pair, half) = (
    lib[k] for k in "sign sets transpose mm eye add scale gen wedge exp_nil "
    "replace left plus matvec pair half".split()
)


def degree(p, k):
    return {w: x for w, x in p.items() if len(w) == k}


def subword(p, stop, key):
    return {w[len(key):]: x for w, x in p.items()
            if tuple(i for i in w if i < stop) == key}


def norm2(p):
    return sum(t*t for t in p.values())


def line(chi, a, b, c, d):
    """A chiral first row and its partner on two paired coordinates."""
    return (chi, (a, b, c, d), (-b, a, -d, c))


def paired_polynomial(lines, heights):
    """Two original quartet polynomials of Words with all rows applied."""
    args = {(chi, i): add(*(scale(row[i], gen(2*j+k))
                            for j, (tag, *rows) in enumerate(lines)
                            if tag == chi for k, row in enumerate(rows)))
            for chi in (-1, 1) for i in range(4)}
    blocks = []
    for j, (c, s) in enumerate(heights):
        a, b, x, y = (args[chi, 2*j+k] for chi in (1, -1) for k in (0, 1))
        blocks.append(add({(): c*c}, scale(c*s, wedge(a, y)),
                          scale(-c*s, wedge(b, x)), scale(-s*s, wedge(a, b, x, y))))
    return wedge(*blocks)


def read(p, lines, start=2, reverse=False):
    # Contract by the complete lines retaining the free variables as well.
    for j in range(start, len(lines)):
        s = lines[j][0]*(-1 if reverse else 1)
        p = add(p, scale(s, left(2*j+1, left(2*j, p))))
    return p


def path(point, side, axes):
    start = [x-x % side for x in point]
    result = [tuple(start)]
    while side > 1:
        side //= 3
        for i in axes:
            for _ in range((point[i]//side % 3)*side):
                start[i] += 1
                result.append(tuple(start))
    if result[-1] != point:
        raise ValueError("wrong endpoint")
    return tuple(result)


def tails(a, b):
    n = 0
    for u, v in zip(a, b):
        if u != v:
            break
        n += 1
    if not n:
        raise ValueError("no common root")
    return a[n-1:], b[n-1:]


def inv2(a):
    (x, y), (u, v) = a
    d = x*v-u*y
    return ((F(v, d), F(-y, d)), (F(-u, d), F(x, d)))


def mul(a, t):
    return tuple(tuple(t*x for x in row) for row in a)


def matadd(*arrays):
    return tuple(tuple(sum(col) for col in zip(*rows, strict=True))
                 for rows in zip(*arrays, strict=True))


class Checks(unittest.TestCase):
    def test_versions(self):
        self.assertEqual(len(PINS), 26)
        count = 0
        for filename, digest in PINS.items():
            self.assertEqual(blob(ROOT/filename), digest, filename)
            data = (ROOT/filename).read_text()
            self.assertEqual(data.count("$$") % 2, 0)
            if "_review_dec26" in filename:
                target = filename.replace("_review_dec26", "_dec26")
                self.assertIn(PINS[target], data)
                self.assertIn("ACCEPT", data)
                continue
            found = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data)
            self.assertGreaterEqual(len(found), 8)
            for target, pin in found:
                self.assertEqual(blob(ROOT/target), pin, (filename, target))
                count += 1
        print(f"Matched {count} proof inputs and {len(PINS)} proof and review pins.")

    def test_contracted_quadratic_and_odd_projection(self):
        stats = Counter()
        out = (line(1, 1, 0, 1, 1), line(-1, 0, 1, -1, 1),
               line(1, 1, 2, 0, -1))
        for q, r in product(((3, 4), (0, 1), (1, 0)), repeat=2):
            for k, chi in product(range(3), (1, -1)):
                rows = (line(1, 1+k, -1, 2, k), line(chi, k+2, 1, 1, -1))
                for obs in ((), out[:1], out[:2], out, out[:2]+out[:1]):
                    lines = rows+obs
                    z = paired_polynomial(lines, (q, r))
                    t = lambda *w: subword(z, 4, w)
                    h = read(z, lines)
                    self.assertEqual(read(h, lines, reverse=True), z)
                    rt = lambda *w: subword(h, 4, w)
                    p = h.get((), 0)
                    f, g = h.get((0, 1), 0), chi*h.get((2, 3), 0)
                    fg = chi*h.get((0, 1, 2, 3), 0)
                    a, b = h.get((0, 2), 0), h.get((0, 3), 0)
                    self.assertGreaterEqual(min(p, f, g, fg), 0)
                    self.assertEqual(norm2(t()), p*p)
                    self.assertEqual(norm2(t(0))+norm2(t(1)), 2*p*f)
                    self.assertEqual(p*fg, f*g-chi*(a*a+b*b))
                    self.assertEqual(sum(norm2(t(i, j)) for i in (0, 1)
                                         for j in (2, 3)), 2*p*fg+2*f*g)
                    rhs = add(scale(a, rt()), scale(-1, wedge(degree(rt(0), 1), rt(2))))
                    self.assertEqual(scale(p, rt(0, 2)), rhs)
                    wrong = add(scale(a, rt()), scale(-1, wedge(rt(0), rt(2))))
                    stats["missing degree projection"] += wrong != rhs
                    residual = add(scale(p, t(0, 2)), scale(-a, t()))
                    self.assertLessEqual(norm2(residual), 24*p*p*f*g)
                    stats["zero p"] += int(not p)
                    stats["saturated p"] += int(bool(p and not z.get((), 0)))
                    if chi == -1:
                        c, d = F(2, 3), F(-5, 4)
                        shift = add(scale(c, add(wedge(gen(0), gen(2)), wedge(gen(1), gen(3)))),
                                    scale(d, add(wedge(gen(0), gen(3)),
                                                 scale(-1, wedge(gen(1), gen(2))))))
                        val = -wedge(exp_nil(scale(-1, shift)), h).get((0, 1, 2, 3), 0)
                        self.assertEqual(val, fg-2*(c*a+d*b)+(c*c+d*d)*p)
                        self.assertGreaterEqual(val, 0)
                        self.assertEqual(p*val, f*g+(a-c*p)**2+(b-d*p)**2)
                        stats["second projection contributes"] += b != d*p
        self.assertEqual(len(stats), 4)
        self.assertGreater(min(stats.values()), 0)
        print("Complete line controls", dict(stats))

    def test_neutral_sum_and_probes(self):
        physical = (line(1, 1, 0, 0, 0), line(-1, 0, 0, 1, 0),
                    line(1, 0, 0, 1, 0), line(-1, 1, 0, 0, 0))
        probes = (line(1, 1, 0, 1, 0), line(-1, 0, 1, 0, 0), line(1, 1, 0, 1, 0))
        weights = (F(-2), F(3, 2))
        c = F(7, 5)
        detects = 0
        for q, r in product(((3, 4), (0, 1), (1, 0)), repeat=2):
            z = paired_polynomial(physical+probes, (q, r))

            def readings(value):
                def p(*ids):
                    return sign(ids)*value.get(tuple(sorted(ids)), 0)
                b = sum(w*p(4*i, 4*i+2) for i, w in enumerate(weights))
                bc = sum(w*p(4*i+1, 4*i+3) for i, w in enumerate(weights))
                self.assertEqual(b, bc)
                signed = c*c*p()-c*(b+bc)
                unsigned = 0
                for i, w in enumerate(weights):
                    for j, v in enumerate(weights):
                        signed += w*v*p(4*i, 4*i+2, 4*j+1, 4*j+3)
                        fg = -p(4*i, 4*i+1, 4*j+2, 4*j+3)
                        self.assertGreaterEqual(fg, 0)
                        unsigned += 2*abs(w*v)*fg
                a = signed+unsigned
                self.assertGreaterEqual(min(a, p(), p(0, 1), -p(2, 3)), 0)
                self.assertLessEqual((b-c*p())**2, p()*a)
                return (p(), p(0, 1), -p(2, 3), a, signed)

            values = {}
            for s in sets(range(3)):
                ids = tuple(8+2*i+j for i in s for j in (0, 1))
                keep = {tuple(i for i in w if i < 8): x*prod(probes[i][0] for i in s)
                        for w, x in z.items() if tuple(i for i in w if i >= 8) == ids}
                v = readings(keep)
                detects += v[4] < 0
                if {0, 2} <= set(s):
                    self.assertFalse(any(v))
                values[s] = v
            for radii in ((1, 2, 3), (0, 3, 0), (3, 1, 0), (0, 0, 0)):
                out = z
                for j, rho in enumerate(radii):
                    out = add(out, scale(probes[j][0]*rho, left(9+2*j, left(8+2*j, out))))
                measured = readings({w: x for w, x in out.items() if not w or w[-1] < 8})
                for index, v in enumerate(measured):
                    self.assertEqual(v, sum(a[index]*prod(radii[j] for j in s)
                                            for s, a in values.items()))
        self.assertGreater(detects, 0)  # The signed summand alone need not be positive.

    def test_left_derivative_and_equation_shift(self):
        # Physical and auxiliary marks have the same underlying pair of letters.
        tau, eq, raw, aux, ordinary, lam = (tuple(gen(2*j+i) for i in range(2))
                                          for j in range(6))
        cinv = ((0, -1), (1, 0))
        fields = ((1, -2), (3, 4))
        theta = matvec(transpose(fields), tau)
        e = matvec(cinv, eq)
        z = plus(raw, aux)
        c = F(-3, 7)
        # The ordinary contact on the entire stack less the centered stack.
        total = plus(theta, z, ordinary)
        centered = plus(theta, aux)
        full = add(half(total, cinv), scale(-1, half(centered, cinv)), pair(eq, cinv, total))
        group = add(pair(eq, cinv, ordinary), pair(theta, cinv, plus(eq, ordinary, raw)),
                    pair(eq, cinv, z), pair(ordinary, cinv, z), half(ordinary, cinv),
                    pair(aux, cinv, raw), half(raw, cinv))
        self.assertEqual(full, group)
        self.assertEqual(exp_nil(group), exp_nil(full))
        self.assertNotEqual(full, add(group, scale(-1, pair(aux, cinv, raw))))
        # Extract dummy physical tags first, including their sign on going
        # from the bilinear in the exponent to an ordered field biword.
        for emit in (wedge(), wedge(*lam)):
            for f in (fields, ((1, 1), (1, 1)), eye(2)):
                theta = matvec(transpose(f), tau)
                mix = add(pair(eq, cinv, theta), pair(theta, eye(2), lam))
                at_two = left(1, left(0, wedge(exp_nil(mix), emit)))
                moved = matvec(f, plus(lam, e))
                self.assertEqual(at_two, scale(-1, wedge(*moved, emit)))
                contact = add(scale(-1, wedge(*matvec(f, e))), scale(c, wedge(*e)))
                all_letters = add(at_two, scale(c, wedge(*plus(lam, e), emit)),
                                  scale(5, emit))
                both = {w: x for w, x in all_letters.items() if 2 in w and 3 in w}
                self.assertEqual(both, wedge(contact, emit))
                self.assertNotEqual(both, scale(-1, wedge(contact, emit)))
                for i in (10, 11):
                    # Hits kill the deterministic scalar. Without a hit on
                    # the physical factor it remains ahead of the other word.
                    p = add(scale(-1, wedge(*moved)), scale(c, wedge(*plus(lam, e))), {(): 5})
                    self.assertEqual(left(i, all_letters),
                                     add(wedge(left(i, p), emit), wedge(p, left(i, emit))))

    def test_trees_on_two_meshes_and_color_projection(self):
        stats = Counter()
        for dim, side in ((2, 27), (3, 9), (4, 9)):
            for axes in (range(dim), tuple(reversed(range(dim)))):
                data = {x: path(x, side, axes) for x in product(range(side), repeat=dim)}
                for x, a in data.items():
                    for k, v in enumerate(a):
                        self.assertEqual(data[v], a[:k+1])
                        stats["prefixes"] += 1
                    b = path(x, side//3, axes)
                    self.assertEqual(a[-len(b):], b)
                    cell = tuple(xi//(side//3) for xi in x)
                    for i in range(4):
                        y = tuple((xi*(2*i+1)+i+1) % side for xi in x)
                        aa, bb = tails(a, data[y])
                        self.assertEqual(set(aa).intersection(bb), {aa[0]})
                        self.assertGreaterEqual(4*max(abs(u-v) for u, v in zip(aa[0], x)),
                                                len(aa)-1)
                        if tuple(yi//(side//3) for yi in y) == cell:
                            self.assertEqual(tails(b, path(y, side//3, axes)), (aa, bb))
                            stats["same subcube"] += 1
                        stats["tails"] += 1
        self.assertGreater(min(stats.values()), 0)
        print("Ternary trees", dict(stats))
        group = [tuple(tuple(s[i]*int(p[i] == j) for j in range(3)) for i in range(3))
                 for p in permutations(range(3)) for s in product((-1, 1), repeat=3)
                 if sign(p)*prod(s) == 1]
        self.assertEqual(len(group), 24)
        wrong = 0
        for a, b in zip(group, reversed(group)):
            for i, j, k, l in product(range(3), repeat=4):
                ref = 8*int(i == j)*mm(transpose(a), b)[k][l]
                self.assertEqual(sum(mm(g, a)[i][k]*mm(g, b)[j][l] for g in group), ref)
                wrong += ref != 8*int(i == j)*mm(a, transpose(b))[k][l]
        self.assertGreater(wrong, 0)
        # A complete summed internal color trace. Entrywise absolute
        # values before the common trace would lose the cancellation.
        for h in group:
            a = matadd(h, mul(transpose(h), -1))
            self.assertEqual(sum(a[i][i] for i in range(3)), 0)
        a = ((0, 1, 0), (-1, 0, 0), (0, 0, 0))
        h = ((F(3, 5), F(4, 5), 0), (F(-4, 5), F(3, 5), 0), (0, 0, 1))
        self.assertEqual(mm(h, transpose(h)), eye(3))
        contractions = [mm(a, h)[i][j]*h[i][j] for i, j in product(range(3), repeat=2)]
        self.assertEqual(sum(contractions), 0)
        self.assertEqual(sum(map(abs, contractions)), F(48, 25))

    def test_nonlinear_legendre_and_shared_births(self):
        def log_one(p):
            self.assertEqual(p.get((), 0), 1)
            t = add(p, {(): -1})
            total, term = {}, t
            for n in range(1, 5):
                total = add(total, scale(F((-1)**(n+1), n), term))
                term = wedge(term, t)
            self.assertEqual(term, {})
            return total

        def kron(a, b):
            return tuple(tuple(x*y for x in row for y in r) for row in a for r in b)

        def solve(p, inverse):
            phi = tuple(gen(i) for i in range(4, 8))
            logp = log_one(p)
            gradient = tuple(left(i, logp) for i in range(4, 8))
            eta = ({},)*4
            for order in (1, 3, 5, 7):
                repl = dict(enumerate(eta, 4))
                err = tuple(degree(add(z, scale(-1, replace(v, repl))), order)
                            for v, z in zip(gradient, phi, strict=True))
                eta = plus(eta, matvec(inverse, err))
            repl = dict(enumerate(eta, 4))
            self.assertEqual(tuple(replace(g, repl) for g in gradient), phi)
            k = add(replace(logp, repl), scale(-1, pair(eta, eye(4), phi)))
            self.assertEqual(tuple(left(i, k) for i in range(4, 8)), eta)
            return k, repl

        c = ((0, 1), (-1, 0))
        cinv = mul(c, -1)
        t = wedge(gen(0), gen(1))
        q = (gen(2), gen(3))
        eta = tuple(gen(i) for i in range(4, 8))
        stats = Counter()
        for depth, prob, spectators in product((3, 9), (F(1, 2), F(1, 4)), (False, True)):
            # Ratio depth^2 and one real unit direction of its coisometry.
            step = F(1, depth)
            fresh = F(1-step**2, 2)
            shift = pair(q, ((1, 2, 0, 1), (1, 0, -1, 3)), eta) if spectators else {}
            main, extra, correction = {}, {}, {}
            avg = mul(eye(2), 0)
            for sg, w in ((1, prob), (-1, 1-prob)):
                l = ((1, 0), (sg*step, 1))
                a = mm(l, ((F(1, 2), 0), (0, fresh)), transpose(l))
                self.assertEqual(a[0][1], sg*step/2)
                self.assertEqual(a[1][1], F(1, 2))
                avg = matadd(avg, mul(a, w))
                poly = exp_nil(add(half(eta, kron(a, cinv)), shift))
                main = add(main, scale(w, poly))
                extra = add(extra, scale(w*(1+3*sg), poly))
                if spectators:
                    correction = add(correction, scale(w*(sg-3), wedge(*q, poly)))
            j_inv = kron(inv2(avg), c)
            self.assertEqual(mm(j_inv, kron(avg, cinv)), eye(4))
            self.assertTrue(all(x >= F(1, 8) for x in
                                (avg[0][0]+avg[0][1], avg[0][0]-avg[0][1])))
            z = add(main, wedge(t, add(extra, correction)))
            k, _ = solve(z, j_inv)
            normal, solution = solve(main, j_inv)
            # Ratio before inversion. Its difference from the true marked
            # coefficient detects dropping the nonlinear inverse source.
            numer = add(extra, correction)
            inv_main = exp_nil(scale(-1, log_one(main)))
            ratio = wedge(numer, inv_main)
            self.assertEqual(wedge(ratio, main), numer)
            full = replace(ratio, solution)
            got = left(1, left(0, k))
            self.assertEqual(got, full)
            self.assertEqual(k, add(normal, wedge(t, full)))
            self.assertEqual(replace(full, {4+i: left(4+i, log_one(main))
                                            for i in range(4)}), ratio)
            no_local, _ = solve(add(main, wedge(t, extra)), j_inv)
            self.assertEqual(add(k, scale(-1, no_local)),
                             wedge(t, replace(wedge(correction, inv_main), solution)))
            linear = {i: degree(v, 1) for i, v in solution.items()}
            stats["nonlinear inverse"] += replace(ratio, linear) != full
            stats["double equation"] += bool(correction and k != no_local)
            stats["shift at zero field"] += (
                replace(full, dict.fromkeys(range(4, 8), {})) !=
                replace(ratio, dict.fromkeys(range(4, 8), {})))
            self.assertTrue(degree(log_one(main), 4))
            self.assertTrue(degree(replace(full, {2: {}, 3: {}}), 2))
        self.assertGreater(min(stats.values()), 0)
        print("Mixed noise controls", dict(stats))

    def test_triangular_noise_and_cutoff_real_part(self):
        for depth in (1, 3, 9, 27):
            # Same coordinate in transported frames. The first entry is
            # the real part of noise plus the actual mean covariance.
            for ratio in (9, 81):
                root = 3 if ratio == 9 else 9
                s = F(depth+1, 2*depth)
                c = F(ratio-1, 2*ratio)
                for orientation in (-1, 1):
                    l = ((1, 0), (F(orientation, root), 1))
                    re = mm(l, ((s, 0), (0, c)), transpose(l))
                    self.assertEqual(re[1][1], F(ratio*depth+1, 2*ratio*depth))
                    self.assertEqual(re[0][1], F(orientation, root)*s)
                    self.assertEqual(mm(inv2(l), re, transpose(inv2(l))), ((s, 0), (0, c)))
                    self.assertGreaterEqual(c, F(1, 3))
                    self.assertGreaterEqual(s, F(1, 2))
                    for u, v in product(range(-4, 5), repeat=2):
                        row = ((u, v),)
                        y = mm(row, re, transpose(row))[0][0]
                        self.assertGreaterEqual(y, F(3, 16)*(u*u+v*v))
        # A repeated field gives identical rows and no new independent birth.
        self.assertEqual(mm(((1, -1),), ((1, 1), (1, 1))), ((0, 0),))
        with self.assertRaises(ZeroDivisionError):
            inv2(((1, 1), (1, 1)))

    def test_odd_degree_transfer_and_two_steps(self):
        outputs = set()
        for initial, change in product((2,), (0, 1, 3)):
            # Flat linear substitutions, one argument correction or one
            # connected grade-one cubic. Each contraction takes two degrees.
            d = initial+change
            for pairs in range(1+d//2):
                rem = d-2*pairs
                if change:
                    outputs.add(rem)
                    for more in range(1+rem//2):
                        self.assertIn(rem-2*more, (1, 3, 5))
                else:
                    self.assertIn(rem, (0, 2))
        self.assertEqual(outputs, {1, 3, 5})
        self.assertNotIn(2, outputs)
        self.assertIn(2, {n+1 for n in outputs})
        for r in (2, 3):
            for i in range(7):
                self.assertGreaterEqual(max(r-i, 0)+i, r)
                self.assertEqual(max(r-i, 0)+i, max(r, i))
        # A short abstraction of the two-step error recurrence. The first
        # correction is odd, an even return via a second insertion survives.
        counts = Counter()
        for depth in range(1, 17):
            d = {(0, 0): 1}
            for _ in range(depth):
                e = Counter()
                for (order, channel), a in d.items():
                    e[order, channel] += a
                    if order < 2:
                        e[order+1, 1-channel] += a
                d = e
            self.assertEqual(d[1, 0], 0)
            self.assertEqual(d[1, 1], depth)
            self.assertEqual(d[2, 0], depth*(depth-1)//2)
            counts["odd return"] += bool(d[2, 0])
        self.assertEqual(counts["odd return"], 15)

    def test_interval_products_and_lift(self):
        roots = [3**i for i in (1, 1, 2, 2, 2, 4, 4, 8)]
        ratios = [u*u for u in roots]
        h = [1, 2, 2, 3, 4, 4, 8, 9, 9]
        t = [F(1, 1+i) for i in range(9)]
        controls = 0
        for odd in (False, True):
            main = [F(h[i], h[i+1])*(t[i]/t[i+1] if odd else F(h[i], h[i+1]))
                    for i in range(8)]
            blocks = [mul(((1, F(i % 2, 100+i)), (F((i+1) % 2, 107+i), 1)), m)
                      for i, m in enumerate(main)]
            original = [mul(a, F(1, u**(7 if odd else 6)))
                        for a, u in zip(blocks, roots, strict=True)]
            units = roots if odd else ratios
            for k in range(9):
                unscaled, lift = ((0,), (0,)), eye(2)
                ordered, inverse, wrong = eye(2), eye(2), eye(2)
                current = ((0,), (0,))
                force = [((i+1,), (1-2*i,)) for i in range(8)]
                for end in range(k, 9):
                    if end > k:
                        i = end-1
                        ordered = mm(ordered, blocks[i])
                        inv = inv2(blocks[i])
                        inverse = mm(inv, inverse)
                        wrong = mm(wrong, inv)
                        current = mm(inv, matadd(current, mul(force[i], -1)))
                        # Products (4) in the original mesh units, lifting the
                        # actual unscaled input after subtracting the forcing.
                        step = mul(inv2(original[i]), F(1, ratios[i]**4))
                        forcing = mul(force[i], F(1, prod(units[k:i])))
                        unscaled = mm(step, matadd(unscaled, mul(forcing, -1)))
                        lift = mm(step, lift)
                    self.assertEqual(mm(ordered, inverse), eye(2))
                    self.assertEqual(prod(main[k:end]), F(h[k], h[end])*
                                     (t[k]/t[end] if odd else F(h[k], h[end])))
                    self.assertEqual(mul(lift, prod(units[k:end])), inverse)
                    self.assertEqual(mul(unscaled, prod(units[k:end])), current)
                    direct = ((0,), (0,))
                    for i in range(k, end):
                        v = force[i]
                        for l in range(i, end):
                            v = mm(inv2(blocks[l]), v)
                        direct = matadd(direct, mul(v, -1))
                    self.assertEqual(current, direct)
                    controls += inverse != wrong
        self.assertGreater(controls, 0)

    def test_total_root_cover_and_costs(self):
        eps = F(1, 10**9)
        theta, lam = 3-2*eps, 3-eps
        cover = F(2, 5)
        self.assertEqual(F(4, 3)-cover, F(14, 15))
        self.assertLess(F(14, 15), 1)
        self.assertLess(-F(1, 2)+F(2, 40), -cover)
        self.assertLess(F(1, 5)+theta/32-lam/2, 0)
        self.assertGreater(theta/32-2*eps, F(1, 16))
        self.assertGreater(F(1, 2)-F(3, 32)-2*eps, F(1, 16))
        self.assertLess(F(1, 5)+1, F(4, 3))
        self.assertGreater(F(1, 5), F(1, 10))
        self.assertLess(2+theta-4*lam, 0)
        self.assertEqual(5-4-1, 0)
        nu = F(1, 10)
        for q in range(1, 5):
            delta = 4-(F(7, 2) if q % 2 else 3)-F(q, 2)
            self.assertEqual(delta, 0 if q <= 2 else -1)
            self.assertLessEqual(-F(q, 2)+nu, -F(2, 5))
        self.assertLess(-4+2+nu, 0)
        self.assertEqual(4-2, 2)  # Uncentered count-two scalar in scaled units.
        # Summation at one distinguished occurrence has no child factor.
        for L in (3, 9, 27, 81):
            self.assertLessEqual(F(1, L**3), F(1, 4))
            self.assertGreater(F(L**4, L**3), 1)
        # Exact rational cover restoration for y=u^5. The extra
        # insertion passes through a linear majorant while earlier
        # scalar entries remain outside all later integrations.
        for u in range(2, 67):
            r = F(1, u*u)
            total, scalar, costs = 1, 0, []
            while r < 2:
                nxt = min(2, 2*r)
                self.assertLessEqual(nxt/9, r/4)
                cost = (1+1/r)**2
                costs.append(cost)
                scalar += cost*total
                total *= cost
                r = nxt
            m = len(costs)
            self.assertLess(2**(m-1), 2*u*u)
            self.assertGreaterEqual(2**m, 2*u*u)
            self.assertEqual(scalar, sum(prod(costs[:j]) for j in range(1, m+1)))
            self.assertLess(scalar, m*total)
            self.assertLessEqual(total+scalar, (1+(1+u*u)**2)**(m+1))
        # Real rotations preserve the squared norm through an entire
        # list. A per-coordinate factor greater than one does not.
        a, b = F(1), F(0)
        for _ in range(100):
            a, b = (3*a-4*b)/5, (4*a+3*b)/5
            self.assertEqual(a*a+b*b, 1)
        self.assertGreater(F(101, 100)**100, 2)

    def test_records_for_overlaps(self):
        # Values are twice the exponent of a. The first entry of each
        # pair records whether the endpoint uses a physical slot.
        records = {"ordinary": (0, 5), "ordinary hit": (1, 6),
                   "equation hit": (1, 4), "ordinary output": (0, 10),
                   "equation output": (0, 8)}
        cycles = lib["cycle_lengths"]
        zero = set()
        count = 0
        for n in range(1, 5):
            for record in product(*[[j for j in range(-1, n) if i != j] for i in range(n)]):
                cs = cycles(record)
                deleted = n-sum(map(len, cs))
                price = 2*deleted+8*len(cs)
                self.assertGreaterEqual(5*n-price, n+2*(n % 2))
                for kinds in product(records, repeat=n):
                    hit = sum(records[i][0] for i in kinds)
                    if hit > 2:
                        continue
                    total = sum(records[i][1] for i in kinds)-price
                    # Zero auxiliary incidence, or possibly a single hit on
                    # the bilinear by an auxiliary row still summed in space.
                    for loss in ((2, 1, 0) if not hit else (0,)):
                        count += 1
                        self.assertGreaterEqual(total-loss, 0)
                        if total == loss:
                            zero.add((kinds, loss, tuple(map(len, cs))))
        self.assertEqual(zero, {(("ordinary",)*2, 2, (2,)), (("equation hit",)*2, 0, (2,))})
        self.assertEqual(2*F(3, 2)+1-4, 0)
        self.assertEqual(1+F(5, 2)-4, F(-1, 2))
        self.assertEqual(1+5-4, 2)
        print("Checked", count, "endpoint systems with two critical cases.")

    def test_local_six_coefficients_and_equation_frames(self):
        # One complete 3^4 subcube. The finite rotation group below
        # has exactly the first and second adjoint moments needed here.
        axes = (0, 2, 3, 1)
        group = [tuple(tuple(s[i]*int(p[i] == j) for j in range(3)) for i in range(3))
                 for p in permutations(range(3)) for s in product((-1, 1), repeat=3)
                 if sign(p)*prod(s) == 1]
        sites = list(product(range(3), repeat=4))
        rows, paths = {}, {}
        for j, z in enumerate(sites):
            paths[z] = path(z, 3, axes)
            a = eye(3)
            for p in paths[z][1:]:
                a = mm(a, group[sum((i+2)*k for i, k in enumerate(p)) % 24])
            for r in range(2):
                u = tuple(tuple((j*(i+2+r)+k*(1+j*r)+i*i+5*r) % 13-6
                                for k in range(3)) for i in range(4))
                rows[r, z] = mm(u, transpose(a))
        cinv = ((0, -1, 0, 0), (1, 0, 0, 0),
                (0, 0, 0, 1), (0, 0, -1, 0))
        xi = [tuple(gen(3*i+k) for k in range(3)) for i in range(4)]
        psi = transpose(tuple(matvec(cinv, row) for row in transpose(xi)))
        pairs = tuple(combinations(range(4), 2))
        monomials = {p: pair(psi[p[0]], eye(3), psi[p[1]]) for p in pairs}
        b = {p: F(2*j-7, 5) for j, p in enumerate(pairs)}
        counter = add(*(scale(b[p], monomials[p]) for p in pairs))
        means = []
        for limit in (1, 3, 9):
            # Accumulate the unprojected color tensor for the ordered
            # site sum, independently of its projected spin trace.
            tensor = [[0]*12 for _ in range(12)]
            trace = Counter()
            count = 0
            for z in sites:
                keep = [w for w in sites if max(map(len, tails(paths[z], paths[w]))) <= limit]
                count += len(keep)
                x, y = rows[0, z], matadd(*(rows[1, w] for w in keep))
                flat = sum(y, ())
                for i, v in enumerate(sum(x, ())):
                    for j, u in enumerate(flat):
                        tensor[i][j] += v*u
                gram = mm(x, transpose(y))
                for i, j in pairs:
                    trace[i, j] += gram[i][j]-gram[j][i]
            self.assertEqual(count == len(sites), limit == 1)
            self.assertEqual(count == len(sites)**2, limit == 9)
            kappa = {p: b[p]-F(trace[p], 3*len(sites)) for p in pairs}
            expected = add(*(scale(kappa[p], monomials[p]) for p in pairs))
            means.append(kappa)
            actual = {}
            for g in group:
                letters = tuple(v for row in psi for v in matvec(transpose(g), row))
                raw = pair(letters, tensor, letters)
                actual = add(actual, scale(F(1, len(group)),
                                           add(counter, scale(F(-1, len(sites)), raw))))
            self.assertEqual(actual, expected)
            self.assertNotEqual(expected, counter)
            self.assertNotEqual(expected, add(*(scale(kappa[i, j], pair(xi[i], eye(3), xi[j]))
                                                for i, j in pairs)))
            self.assertEqual(len(actual), 18)
            # Pull back to the equation frame. Every diagonal color
            # reads its own coefficient, every mixed color reads zero.
            inv = transpose(tuple(matvec(transpose(cinv), row) for row in transpose(xi)))
            back = replace(actual, dict(enumerate(sum(inv, ()))))
            for i, j in pairs:
                for m, n in product(range(3), repeat=2):
                    self.assertEqual(left(3*j+n, left(3*i+m, back)).get((), 0),
                                     kappa[i, j]*int(m == n))
        self.assertEqual(len({tuple(v.values()) for v in means}), 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
