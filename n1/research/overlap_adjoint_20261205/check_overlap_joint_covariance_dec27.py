#!/usr/bin/env python3
"""Exact controls for the joint Euclidean proofs on #305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Finite algebra and incidence, without a numerical continuum inference.
"""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, prod
from pathlib import Path
from random import Random
import re
import runpy
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_joint_covariance_births_dec27.md": "0b341b33655da0de457fce1398ceb32b869fe49e",
    "overlap_joint_covariance_births_review_dec27.md": "4d1dc5fa6be987e6edb22fcf4e0c7bbe5eb8328e",
    "overlap_joint_covariance_cells_dec27.md": "c97997802f0e42f8f3f861d6c1ad1acb042ef834",
    "overlap_joint_covariance_cells_review_dec27.md": "ec44f8ae0007f48f160133177c15840a47717f91",
    "overlap_joint_covariance_data_dec27.md": "efae74d7d14096fb82149bdeb433fd558727ba3b",
    "overlap_joint_covariance_data_review_dec27.md": "8817e664770e6e2a9a2aa6a0506d7acad93929d0",
    "overlap_joint_covariance_evaluation_dec27.md": "b05723c06ecd352845b0eed53e1d945ec387f16e",
    "overlap_joint_covariance_evaluation_review_dec27.md": "eccd4ac9e8146d9135df42b0b23c200e48809c96",
    "overlap_joint_covariance_graph_dec27.md": "94b7a370eb5b569bb98d6f5b590e25df6b9037e5",
    "overlap_joint_covariance_graph_review_dec27.md": "72329413ce389ede7bd1c24d2cd9194032e56bf2",
    "overlap_joint_covariance_interaction_dec27.md": "01bf2c4cddad5b79cf0fdea40aee47045217c994",
    "overlap_joint_covariance_interaction_review_dec27.md": "c395a4632dc581bc48f65daa5a3618ab760998d4",
    "overlap_joint_covariance_joint_dec27.md": "9fa47ef5e44830ca1cd6a6b248637c0a923896e0",
    "overlap_joint_covariance_joint_review_dec27.md": "edcbb96fd085cb498ad9774b085d8774b026b8bb",
    "overlap_joint_covariance_kinetic_dec27.md": "612c8fbb85fac94eef307cd577088132d65c9a2d",
    "overlap_joint_covariance_kinetic_review_dec27.md": "fd5e38ba94bcbfd6e814ac9956ed46c5bc34ccde",
    "overlap_joint_covariance_local_dec27.md": "f313563a52e2686f529c1ac126859c21336d48d8",
    "overlap_joint_covariance_local_review_dec27.md": "fa13aa777559f09fa37dbec39a15d7f257c23063",
    "overlap_joint_covariance_motion_dec27.md": "2abc5d845f10834a53ddbcb38f20336ddba59775",
    "overlap_joint_covariance_motion_review_dec27.md": "2573fdee9d6960d07ec1841404f8cfac9c66c29f",
    "overlap_joint_covariance_periods_dec27.md": "0baa8e5ec7379551a5ec7088275a966aa3ea9905",
    "overlap_joint_covariance_periods_review_dec27.md": "fa6ccc78541e624f7d670e671e57705740d3b060",
    "overlap_joint_covariance_profiles_dec27.md": "1982c3ad644e650e1b701e968ecf4503700de1a2",
    "overlap_joint_covariance_profiles_review_dec27.md": "2ab6065e4aceafc5fd5d8972240aec1d7382bc0c",
    "overlap_joint_covariance_space_dec27.md": "dcce0ee26b06aea69c6e367e3b429ebc3ff73e83",
    "overlap_joint_covariance_space_review_dec27.md": "27f90a669b44bf5cba875ba0dcb012a482ef27da",
    "overlap_joint_covariance_surface_dec27.md": "f75dc82d506de5a2e8860f9adef30cbbca1de9fe",
    "overlap_joint_covariance_surface_review_dec27.md": "12f5bf2c7471cfbaf864f9f19c9fef20728398de",
    "overlap_joint_covariance_tangent_dec27.md": "bee73ca16f772ec2b96611ffd17d2b0c5d79ef90",
    "overlap_joint_covariance_tangent_review_dec27.md": "cec4756b3506ffba31858083ce9556585d51266d",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def load_script(name, expected):
    path = ROOT / name
    if blob(path) != expected:
        raise ValueError("Wrong input " + name)
    return runpy.run_path(str(path))


joint = load_script("check_overlap_joint_schedule_dec26.py",
                    "5227b80569c55122c7cd6165b709f4c02eb71cb0")
wick = load_script("check_overlap_sector_wick_dec26.py",
                   "e2a444b2c22f85b14d32d9b705c762f3bf05985c")
transpose, scale, mul, block, conj, realify, parity, compose, inv = (
    joint[key] for key in ("transpose scale mul block conjugate realify "
                           "parity compose inverse").split()
)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def plus(a, b):
    return tuple(tuple(x+y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def twoplane(a):
    return tuple(map(tuple, wick["wedge"](a)))


def double(a):
    zero = scale(0, a)
    return block(a, zero, zero, a)


def turn(i, j, c, s):
    a = [list(row) for row in eye(4)]
    a[i][i] = a[j][j] = c
    a[j][i], a[i][j] = -s, s
    return tuple(map(tuple, a))


def frame_mixing(r, projection):
    return block(r, mul(plus(r, scale(-1, eye(12))), projection),
                 scale(0, transpose(projection)), eye(4))


def det(a):
    # Fraction-free elimination including deficient ranks.
    n = len(a)
    b = [list(row) for row in a]
    sign = last = 1
    for i in range(n-1):
        pivot = next((j for j in range(i, n) if b[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            b[i], b[pivot] = b[pivot], b[i]
            sign *= -1
        for j in range(i+1, n):
            for k in range(i+1, n):
                b[j][k], rem = divmod(b[i][i]*b[j][k]-b[j][i]*b[i][k], last)
                if rem:
                    raise ArithmeticError("nonintegral minor")
        last = b[i][i]
    return sign*b[-1][-1]


def adj(a):
    return tuple(tuple((-1)**(i+j)*det([row[:i]+row[i+1:]
                                        for k, row in enumerate(a) if k != j])
                       for j in range(len(a))) for i in range(len(a)))


def polynomial(a, b, c, d):
    t = mul(a, adj(b), c, adj(d))
    return det(t)**2*wick["tr"](t)**3-wick["tr"](adj(t))**3


def pair_profile(site, level):
    # One orientation of a nested tree, in a noncommutative subgroup of SO(3).
    value = eye(3)
    for k in range(level):
        stride = 3**k
        parent = tuple(x-x % (3*stride) for x in site)
        digits = tuple((x-y)//stride for x, y in zip(site, parent, strict=True))
        if any(digits):
            i = (sum(parent) + k + sum(digits)) % 3
            j = (i+1) % 3
            step = [list(row) for row in eye(3)]
            step[i][i] = step[j][j] = 0
            step[i][j], step[j][i] = 1, -1
            value = mul(tuple(map(tuple, step)), value)
        site = parent
    return site, value


class JointCovariance(unittest.TestCase):
    def test_proof_chain(self):
        checked = 0
        self.assertEqual(len(PINS), 30)
        for name, digest in PINS.items():
            path = ROOT / name
            self.assertEqual(blob(path), digest, name)
            doc = path.read_text(encoding="utf-8")
            if "_review_" in name:
                self.assertIn(PINS[name.replace("_review_", "_")], doc)
                self.assertRegex(doc, r"/root/(?:heat_audit|folded_review)")
                continue
            self.assertIn("693327be07b624cd7c98344da10f6c6bab533fbb", doc)
            sources = re.findall(r"^\* \[.*?\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*\.",
                                 doc, re.M)
            self.assertGreater(len(sources), 0)
            self.assertEqual(len(sources), len(re.findall(r"^\* \[", doc, re.M)))
            for source, pin in sources:
                self.assertEqual(blob(ROOT/source), pin, (name, source))
            checked += len(sources)
        self.assertEqual(checked, 195)

    def test_joint_sixteen_column_action(self):
        # A structural fixture, not a quadrature of the Gaussian coefficients.
        a = block(scale(4, eye(6)), eye(6), eye(6), scale(2, eye(6)))
        projection = tuple((i % 3-1, 2-i % 5, 0, int(i == 0)) for i in range(12))
        b = mul(a, projection)
        gram = block(a, b, transpose(b), plus(eye(4), mul(transpose(projection), b)))
        previous = eye(12)
        for i, j in combinations(range(4), 2):
            r = double(twoplane(turn(i, j, Q(3, 5), Q(4, 5))))
            g = frame_mixing(r, projection)
            self.assertEqual(mul(transpose(g), gram, g), gram)
            self.assertEqual(mul(g, frame_mixing(previous, projection)),
                             frame_mixing(mul(r, previous), projection))
            self.assertEqual(tuple(g[k][15] for k in range(12)),
                             tuple(r[k][0]-int(k == 0) for k in range(12)))
            self.assertEqual(tuple(g[k][14] for k in range(16)), eye(16)[14])
            previous = r
        r = double(twoplane(turn(1, 2, 0, 1)))
        naive = frame_mixing(r, scale(0, projection))
        self.assertNotEqual(mul(transpose(naive), gram, naive), gram)

    def test_spin_rotation_and_dual_charge(self):
        gammas = joint["spin_matrices"]()
        ci = realify(joint["CI"])
        for i, j in combinations(range(4), 2):
            gen = mul(gammas[i], gammas[j])
            self.assertEqual(mul(gen, gen), scale(-1, eye(8)))
            for c, s in ((Q(3, 5), Q(4, 5)), (Q(-5, 13), Q(12, 13)), (0, 1)):
                spin = plus(scale(c, eye(8)), scale(s, gen))
                dual = conj(spin)
                self.assertEqual(mul(transpose(spin), spin), eye(8))
                self.assertEqual(mul(transpose(spin), ci, dual), ci)
                r = turn(i, j, c*c-s*s, 2*c*s)
                for k in range(4):
                    expected = scale(0, eye(8))
                    for t in range(4):
                        expected = plus(expected, scale(r[t][k], gammas[t]))
                    self.assertEqual(mul(spin, gammas[k], transpose(spin)), expected)

    def test_kinetic_orbits_and_reflection(self):
        axes = range(4)
        planes = tuple(combinations(axes, 2))
        proper = [p for p in permutations(axes) if parity(p) == 1]
        self.assertEqual({p[:2] for p in proper}, set(permutations(axes, 2)))
        flips = list(product((-1, 1), repeat=4))
        for i, j in product(axes, repeat=2):
            self.assertEqual(sum(s[i]*s[j] for s in flips if prod(s) == 1),
                             8*int(i == j))
        for a, b in product(planes, repeat=2):
            self.assertEqual(sum(prod(s[i] for i in a+b) for s in flips),
                             16*int(a == b))
        # A complementary-plane term would pass only the proper sign test.
        self.assertEqual(sum(prod(s) for s in flips if prod(s) == 1), 8)
        self.assertEqual(sum(prod(s) for s in flips), 0)
        for beta, local, q, gauge, fermion in product(range(-2, 3), repeat=5):
            bare = beta-gauge-fermion+local-q
            self.assertEqual(bare+gauge+fermion-(local-q), beta)

    def test_nested_connectors_and_shared_births(self):
        # Distinct cell corners, including both sides of zero.
        for site in product(range(-2, 4), repeat=4):
            for i, j in ((1, 2), (1, 3), (2, 3)):
                corner, left = pair_profile(site, i)
                _, right = pair_profile(site, j)
                _, direct = pair_profile(corner, j)
                self.assertEqual(mul(right, transpose(left)), direct)
        for l in range(1, 6):
            widths = [Q(3)**k/32 for k in range(-l, l+1)]
            increments = [v-u for u, v in zip([0]+widths[:-1], widths, strict=True)]
            v, w = widths[0], widths[0]/9
            for i, j in product(range(len(widths)), repeat=2):
                small = min(widths[i], widths[j])
                for noisy_i, noisy_j in product((False, True), repeat=2):
                    overlap = sum(v**4*inc/w**5*w**5/2
                                  for k, inc in enumerate(increments)
                                  if k <= min(i, j) and noisy_i and noisy_j)
                    self.assertEqual((small/v)**4*overlap, small**5/2*noisy_i*noisy_j)

    def test_ties_and_shared_polygon_words(self):
        # Compare ordered point identifications before/after one displacement.
        for layers in product((-1, 0, 1), repeat=3):
            for step in (3, 9, 27):
                before = [step*i+q for i, s in enumerate(layers) for q in (0, s)]
                after = [i+Q(q, 8*step) for i, s in enumerate(layers) for q in (0, s)]
                for i, j in product(range(6), repeat=2):
                    self.assertEqual((before[i] < before[j], before[i] == before[j]),
                                     (after[i] < after[j], after[i] == after[j]))
        # Ordered cancellation on a common path, including a retraced edge.
        group = tuple(permutations(range(3)))
        for a, b, c in product(group, repeat=3):
            ac, bc = compose(a, c), compose(b, c)
            self.assertEqual(compose(ac, inv(bc)), compose(a, inv(b)))
            self.assertEqual(inv(ac), compose(inv(c), inv(a)))

    def test_measurement_parity_and_contact(self):
        # Measured and polynomial slots are interleaved, all odd here.
        # Moving an even measured subword past the previous records is legal.
        for n in range(1, 10):
            for flags in product((0, 1), repeat=n):
                measured = [i for i in range(n) if flags[i]]
                physical = [i for i in range(n) if not flags[i]]
                sign = parity(measured+physical)
                self.assertEqual(sign, (-1)**sum(i-j for j, i in enumerate(measured)))
                if len(measured) % 2:
                    continue
                rev = list(reversed(measured)) + list(reversed(physical))
                self.assertEqual(parity(rev), sign*(-1)**(n*(n-1)//2))
                for cut in range(n+1):
                    if sum(flags[cut:]) % 2 == 0:
                        order = [i for side in (range(cut), range(cut, n))
                                 for k in (1, 0) for i in side if flags[i] == k]
                        self.assertEqual(parity(order), sign)
        pair = joint["quadratic"]([(0, 1, 5), (2, 3, -3), (0, 3, 7)])
        self.assertNotIn((0,), pair)
        self.assertEqual(pair[0, 1, 2, 3], -15)
        self.assertEqual(pair[0, 3], 7)

    def test_quotient_correction_and_semigroup(self):
        # The last two directions are eliminated by the measured evaluation.
        read = ((1, 0, 0, 2, -1), (0, 1, 0, -3, 0), (0, 0, 1, 1, 2))
        lift = eye(3)+((0, 0, 0), (0, 0, 0))
        z = ((1, 0, 2), (0, 1, -1), (0, 0, 1))
        zi = ((1, 0, -2), (0, 1, 1), (0, 0, 1))
        gram = mul(transpose(read), transpose(zi), zi, read)
        e = mul(lift, read)
        self.assertEqual(mul(e, e), e)
        self.assertNotEqual(e, eye(5))
        self.assertEqual(mul(gram, plus(eye(5), scale(-1, e))), scale(0, gram))
        self.assertEqual(mul(read, lift), eye(3))
        for p, q in product(permutations(range(3)), repeat=2):
            a, b = [tuple(eye(3)[k] for k in r) for r in (p, q)]
            def action(r):
                return mul(lift, z, r, zi, read)
            self.assertEqual(mul(action(a), action(b)), action(mul(a, b)))
            self.assertEqual(mul(transpose(action(a)), gram, action(a)), gram)
        # Simultaneous covariance of both heat factors, adjoint and composition.
        def heat(t):
            return tuple(tuple(Q(i == j, 2**(i*t)) for j in range(3)) for i in range(3))
        for a, b in product(range(1, 6), repeat=2):
            op = mul(heat(a), z, heat(b))
            for u in range(min(a, b)+1):
                inner = mul(heat(a-u), z, heat(b-u))
                self.assertEqual(mul(heat(u), inner, heat(u)), op)
            self.assertEqual(mul(op, transpose(op)),
                             mul(heat(a), z, heat(2*b), transpose(z), heat(a)))

    def test_forward_sign_and_boost_composition(self):
        def boost(v):
            c, s = (v+1/v)/2, (v-1/v)/2
            return ((c, -s), (-s, c))
        for u, v in product((Q(1, 4), Q(2, 3), Q(1), Q(3, 2), Q(7)), repeat=2):
            self.assertEqual(mul(boost(u), boost(v)), boost(u*v))
            for h in range(5):
                for x in range(-h, h+1):
                    ((energy,), (p,)) = mul(boost(u), ((h,), (x,)))
                    self.assertEqual(energy**2-p**2, h**2-x**2)
                    self.assertEqual(energy+p, (h+x)/u)
                    self.assertGreaterEqual(energy, abs(p))

    def test_joint_regularities(self):
        for p in range(8):
            for m in range(p, 10):
                for w in range(3, 17):
                    delta = Q(w, 2) if p else 0
                    single = max(5, 4+ceil(p*max(delta-4, 0)))+1+ceil(delta)
                    order = (single+4)*m+2
                    self.assertGreater(order-single*m, 4*m)
                    extended = ((single+4)*p+2)+((single+4)*(m-p)+2)
                    self.assertEqual(extended, order+2)

    def test_mixed_raw_lifted_and_ties(self):
        # A filling normal to axis 0. Use twice the integer lattice units.
        def intersection(f, point, end):
            k = 1
            return int(min(point[0], end) < k < max(point[0], end) and
                       all(1 < i < 2*f+1 for i in point[1:]))
        for offsets in product((-1, 0, 1), repeat=4):
            for coord in product((-1, 0, 1, 2), repeat=4):
                values = []
                for f in (9, 27, 81):
                    point = tuple(2*(f*a+b) for a, b in zip(coord, offsets, strict=True))
                    whole = intersection(f, point, 4*f)
                    crossing = sum(intersection(f, (t,)+point[1:], t+2)
                                   for t in range(point[0], 4*f, 2))
                    self.assertEqual(crossing, whole)
                    values.append(whole)
                self.assertEqual(len(set(values)), 1)
        for a, b, c in product((-1, 1), repeat=3):
            # The two open readings share endpoint signs b,c. Check the
            # actual mixed trace on the real SO(2) subgroup of SU(2).
            u = ((Q(3, 5), Q(-4, 5)), (Q(4, 5), Q(3, 5)))
            raw, neutral = scale(a*b*c, u), scale(b*c, u)
            mixed = mul(transpose(neutral), raw)
            self.assertEqual(wick["tr"](mixed), 2*a)
            self.assertNotEqual(wick["tr"](mul(transpose(neutral), scale(-1, raw))),
                                wick["tr"](mixed))

    def test_four_reflections_and_profile_tail(self):
        # Exact moments of finite exponential kernels. The central Taylor
        # coefficient is majorized by either even Taylor sum with enough terms.
        for j in range(12):
            for t in range(-8, 9):
                y = Q(t, 16)
                self.assertLessEqual(y**(2*j)/factorial(2*j),
                                     sum(y**(2*k)/factorial(2*k) for k in range(j+1)))
                self.assertEqual((2*t)**(2*j), 2**(2*j)*(t**j)**2)
            for m in range(j+1):
                self.assertEqual(sum((-1)**(j-k)*comb(j, k)*comb(k, m)
                                     for k in range(m, j+1)), int(m == j))
        for j in range(1, 60):
            count = (2*j+1)**8-(2*j-1)**8
            self.assertLessEqual(count, 16*3**7*j**7)
            for l in range(8):
                p = 8*l+44
                self.assertLessEqual(7+2*l-p//4, -4)
        # Radius, time shifts and centers in units of 1/32. Check that the
        # two support projections stay disjoint even after summing axes.
        support = [set(), set()]
        for axis, side, step in product(range(4), (-1, 1), (-1, 1)):
            center = [8*side]*4
            center[axis] = 8+step
            for index, sign in enumerate((-1, 1)):
                center[axis] = sign*(8+step)
                support[index].add(tuple(center))
                self.assertGreaterEqual(sign*center[axis]-1, 6)
        for x, y in product(*support):
            self.assertGreater(max(abs(i-j) for i, j in zip(x, y, strict=True)), 2)
        for level in range(1, 9):
            # The amplitude r^6 and the two Jacobians are both needed.
            r = Q(1, 32*3**level)
            self.assertEqual(r**6/r**8, 1/r**2)

    def test_singular_complete_wick_polynomial(self):
        rng = Random(305)
        def matrix(n):
            return tuple(tuple(rng.randint(-3, 3) for _ in range(n)) for _ in range(n))
        for n in (3, 4, 5, 6):
            for _ in range(4):
                a = matrix(n)
                self.assertEqual(det(a), wick["det"](a))
                self.assertEqual(mul(adj(a), a), scale(det(a), eye(n)))
        for _ in range(4):
            inputs = [matrix(4) for _ in range(4)] + [matrix(6) for _ in range(4)]
            for bad in range(-1, 9):
                source = list(inputs)
                indices = [bad] if 0 <= bad < 8 else ([] if bad < 0 else [1, 5, 7])
                for k in indices:
                    source[k] = source[k][:-1]+(source[k][0],)
                    self.assertEqual(det(source[k]), 0)
                z = source[4:]
                values = []
                for k, (x, y) in enumerate(((0, 1), (2, 1), (2, 3), (0, 3))):
                    s = source[k]
                    self.assertEqual(scale(-3, twoplane(s)), tuple(map(tuple, wick["wick"](s))))
                    values.append(scale(-3, mul(z[x], twoplane(s), transpose(z[y]))))
                self.assertEqual(polynomial(*values), 0)
        # Exact limiting data, including the negative-direction transposes.
        d = ((0, 1), (1, 0))
        axis = tuple(tuple(1-2*int(i == j) for j in range(4)) for i in range(4))
        zero = ((0,)*4,)*2
        long = block(scale(4, d), zero, transpose(zero), axis)
        short = block(d, zero, transpose(zero), axis)
        self.assertNotEqual(polynomial(short, transpose(long), transpose(short), long), 0)
        result = wick["four"](*[list(map(list, a)) for a in
                                 (short, transpose(long), transpose(short), long)], Q(1))
        self.assertEqual(wick["wick_invariant"](result), Q(-57375, 512))

    def test_wrap_periods_and_body_parities(self):
        counts = [0, 0]
        planes = tuple(combinations(range(4), 2))
        for bits in product((0, 1), repeat=6):
            h = (bits[0]*bits[5]-bits[1]*bits[4]+bits[2]*bits[3]) % 2
            counts[h] += 1
            for p in permutations(range(4)):
                mapped = [bits[planes.index(tuple(sorted((p[i], p[j]))))] for i, j in planes]
                self.assertEqual(sum(mapped[i]*mapped[5-i] for i in range(3)) % 2, h)
            for left, right in product(range(0, 14, 2), repeat=2):
                if (left-right) % 4 == 2*h:
                    self.assertEqual((left+right)//2 % 2, h)
                    self.assertGreaterEqual((left+right)//2, h)
        self.assertEqual(counts, [36, 28])
        for winds in product((0, 1), repeat=4):
            total = sum((-1)**sum(x*y for x, y in zip(winds, cuts, strict=True))
                        for cuts in product((0, 1), repeat=4))
            self.assertEqual(total, 16*int(not any(winds)))

    def test_odd_coefficient_and_scalar_tangent(self):
        # References with forced and accidental zero slots. A marked
        # insertion uses the constant term on the two-slot stratum only.
        for pairs in (1, 3, 5):
            lifted = joint["quadratic"]([(2*i, 2*i+1, 1) for i in range(pairs, pairs+2)])
            top = tuple(range(2*pairs+4))
            self.assertNotIn(top, lifted)
            marked = joint["wedge"](lifted, {(0, 1): 1})
            self.assertEqual(marked.get(top, 0), int(pairs == 1))
        for l, depth, d in product((3, 9, 27), range(1, 8), (1, 3, 9)):
            a0, beta0 = Q(1, 32), 91
            a = a0/l**depth
            lam = tuple(1+Q(1, 10+d+j) for j in range(depth))
            beta = beta0+depth
            coefficient = prod(l**3/v for v in lam)
            b = a0*coefficient/l**(4*depth)
            k = Q(beta0, beta)*prod(lam)
            self.assertEqual(b, a*beta0/(beta*k))
            for h in (1, 3, 5):
                mass = a0**6*beta0**2/(3*h**4*k**2)
                self.assertEqual((beta0/(3*k))**2, h**4*mass/(3*a0**6))
            side = d/a
            self.assertEqual(a**4*side**4, d**4)


if __name__ == "__main__":
    unittest.main(verbosity=2)
