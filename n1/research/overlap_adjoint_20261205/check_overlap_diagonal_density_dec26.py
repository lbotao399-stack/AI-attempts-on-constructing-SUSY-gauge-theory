#!/usr/bin/env python3
"""#305. Finite identities for the conditional diagonal density and sector proofs.

OpenAI Codex GPT-6 /root under Li Botao, 27 December 2026 UTC.
These comparisons test neither the input estimates nor the analytic limits.
"""
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations_with_replacement, permutations, product
from math import ceil
from pathlib import Path
import re
import runpy
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_diagonal_density_arrays_dec26.md": "4dace7fba8eb17b58343330b2ca7e011e584a432",
    "overlap_diagonal_density_arrays_review_dec26.md": "dc81c1e60354bd53c4c38cd5b6e05487a5e73bf8",
    "overlap_diagonal_density_boundary_dec26.md": "84cb6670d58fe6734892478215f38b24dabe0baa",
    "overlap_diagonal_density_boundary_review_dec26.md": "48159ec9e1408a0fe05b4eda6045536ce79bd929",
    "overlap_diagonal_density_center_dec26.md": "affe0b5d61507114c7eec2b98d59a63fd796f69a",
    "overlap_diagonal_density_center_review_dec26.md": "f3b6bb5eb10ed6de927920a4f005d90b6866c217",
    "overlap_diagonal_density_charges_dec26.md": "f0725bfdee9839073c1b6a4699f8b62d2b297e58",
    "overlap_diagonal_density_charges_review_dec26.md": "d4a1fca2ebb3d0ee1ce1a444c21e665227fcd984",
    "overlap_diagonal_density_fibers_dec26.md": "8b774d4f37e5013115ad45d2af33023fc6f9d25b",
    "overlap_diagonal_density_fibers_review_dec26.md": "d8ca6607159ddfb16470b112a3c0384b5eb82e3e",
    "overlap_diagonal_density_inverse_dec26.md": "8e098c4377c726664d5d7be0770cb4d158a989b2",
    "overlap_diagonal_density_inverse_review_dec26.md": "9e418201f40730be86cebae2e6e3ea16605b05d4",
    "overlap_diagonal_density_local_dec26.md": "35515869cc1bde938293cc00fcd9a11ad9090df2",
    "overlap_diagonal_density_local_review_dec26.md": "6018f24b6e2162eef2249e95bf7cbb125d6c4e9b",
    "overlap_diagonal_density_norm_dec26.md": "9aa07406d81c0526053dc4e3a9777ad3fe560c8b",
    "overlap_diagonal_density_norm_review_dec26.md": "314862bce4016733da2b31a57f21b53e4647d189",
    "overlap_diagonal_density_preparation_dec26.md": "59f7c62b3400cafc12ae0f1d2e9b168c651ef0bb",
    "overlap_diagonal_density_preparation_review_dec26.md": "06de572f2f6122c416ba148be79faf2089a555d5",
    "overlap_diagonal_density_slab_dec26.md": "3baf44b89977cfbce4ebb808ea7e96fdb85e9341",
    "overlap_diagonal_density_slab_review_dec26.md": "090eaa18c6a9854237f750a8fd2ba7794c3fc9a1",
    "overlap_diagonal_density_supported_dec27.md": "c199245d2fb51aaf35eac4d83980bfa8955e12bd",
    "overlap_diagonal_density_supported_review_dec27.md": "3332340ff7e2d7712d135c488817a36a0395554a",
    "overlap_diagonal_density_tempered_dec26.md": "d86d12b4a6a882aa7330ddf524ee465583071b7c",
    "overlap_diagonal_density_tempered_review_dec26.md": "6890d9ab6e9d34d0d537ca04694317b83be9f2be",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


BASE = ROOT / "check_overlap_full_action_dec26.py"
if blob(BASE) != "f5cb0ce1b19e16584200b835afeeafb0175ecb51":
    raise ValueError("Wrong input for the finite algebra")
lib = runpy.run_path(str(BASE))
(sign, transpose, mm, eye, add, scale, gen, wedge, exp_nil,
 partitions, subsets, vadd, vmul, mv, madd, mscale) = (
    lib[k] for k in ("sign transpose mm eye add scale gen wedge exp_nil "
                     "partitions subsets vadd vmul mv madd mscale").split()
)


def inv(a):
    (b, c), (d, e) = a
    return mscale(F(1, b*e-c*d), ((e, -c), (-d, b)))


def sub(a, b):
    return vadd(a, vmul(-1, b))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def diag(d):
    return tuple(tuple(v*int(i == j) for j in range(len(d))) for i, v in enumerate(d))


def multiply_factors(factors):
    return mm(*factors) if factors else eye(2)


def heat(n):
    # Exact finite semigroup for integer lengths.
    return diag((F(1), F(1, 2**n), F(1, 2**n)))


def lifts(steps):
    # Read the first two of three coordinates.
    lifts = [None]*len(steps) + [((1, 0), (0, 1), (2, -3))]
    matrices = [None]*len(steps)
    for i in reversed(range(len(steps))):
        image = mm(steps[i], lifts[i+1])
        matrices[i] = image[:2]
        lifts[i] = mm(image, inv(matrices[i]))
    return lifts, matrices


def force(steps, start, forcing):
    """Evaluate direct propagation and the decomposed recursion separately."""
    d, matrices = lifts(steps)
    vector = start
    c = vector[:2]
    high = sub(vector, mv(d[-1], c))
    reading = c
    for i in reversed(range(len(steps))):
        vector = vadd(mv(steps[i], vector), forcing[i])
        term = vadd(mv(steps[i], high), forcing[i])
        z = term[:2]
        c = vadd(mv(matrices[i], c), z)
        high = sub(term, mv(d[i], z))
        if high[:2] != (0, 0) or vadd(mv(d[i], c), high) != vector:
            raise ArithmeticError("Invalid low and high decomposition")
        reading = vadd(reading, mv(inv(multiply_factors(matrices[i:])), z))
    return reading, vector


class Checks(unittest.TestCase):
    def test_evidence(self):
        self.assertEqual(len(PINS), 24)
        count = 0
        for name, digest in PINS.items():
            self.assertEqual(blob(ROOT/name), digest, name)
            s = (ROOT/name).read_text()
            self.assertEqual(s.count("$$") % 2, 0, name)
            if "_review_" in name:
                self.assertIn(PINS[name.replace("_review_", "_")], s)
                self.assertIn("ACCEPT", s)
                continue
            self.assertIn("693327be07b624cd7c98344da10f6c6bab533fbb", s)
            matches = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", s)
            self.assertGreaterEqual(len(matches), 6, name)
            self.assertEqual(len(matches), len(re.findall(r"\]\([\w./-]+\.md\)", s)))
            for target, actual in matches:
                self.assertEqual(blob(ROOT/target), actual, (name, target))
                count += 1
        print(f"Matched {count} proof inputs and {len(PINS)} proof and review pins.")

    def test_forced_reading_and_single_label(self):
        # A rectangular lift and a different correcting column. In particular
        # the latter has a nonzero complementary part at the starting level.
        steps = [mscale(F(1, 11+i), ((4, i+1, 1), (-1, i+2, 2), (1, i, 5)))
                 for i in range(6)]
        column = ((1, 2), (-1, 3), (1, 4))
        for n in range(1, 7):
            path = steps[:n]
            d, matrices = lifts(path)
            self.assertTrue(all(x[:2] == eye(2) for x in d))
            low = multiply_factors(matrices)
            if n > 1:
                self.assertNotEqual(low, mm(*reversed(matrices)))
            zero = [(0, 0, 0)]*n
            self.assertEqual(force(path, mv(d[-1], (7, -2)), zero)[0], (7, -2))
            single = transpose([force(path, v, zero)[0] for v in transpose(column)])
            self.assertNotEqual(single, column[:2])
            for pos in range(n):
                rhs = zero.copy()
                rhs[pos] = (pos+2, -5, 3*pos+1)
                start = (n, -pos, 2*n+1)
                reading, output = force(path, start, rhs)
                self.assertEqual(mv(low, reading), output[:2])
                a = mv(inv(single), reading)
                new = sub(start, mv(column, a))
                tuned, residual = force(path, new, rhs)
                self.assertEqual(tuned, (0, 0))
                self.assertEqual(residual[:2], (0, 0))
                self.assertEqual(residual, sub(output, force(path, mv(column, a), zero)[1]))

    def test_moment_inverse_and_order(self):
        for n in range(2, 9):
            nil = tuple(tuple(F(i+j+1, i-j+1) if i > j else 0
                              for j in range(n)) for i in range(n))
            polynomial = eye(n)
            power = eye(n)
            for k in range(1, n):
                power = mm(power, nil)
                polynomial = madd(polynomial, mscale((-1)**k, power))
            self.assertEqual(mm(madd(eye(n), nil), polynomial), eye(n))
            self.assertEqual(mm(power, nil), mscale(0, eye(n)))
            self.assertNotEqual(power, mscale(0, eye(n)))
        # S mixes dimensions. Recover the column before rescaling the rows.
        s = ((1, 2), (3, 7))
        for r in (3, 9, 27):
            rescale = diag((r**3, r**5))
            output = mm(s, inv(rescale))
            self.assertEqual(mm(rescale, inv(s), output), eye(2))
            self.assertNotEqual(mm(inv(s), rescale, output), eye(2))

    def test_whole_set_correction(self):
        # Odd sources 0..3 and odd fields 4..9. Test the exponential
        # coefficient against a direct enumeration of its set partitions.
        labels = tuple(range(4))
        for n in range(1, 5):
            active = labels[:n]
            exponent = {}
            for block in subsets(active):
                field = (4+block[0],) if len(block) % 2 else (4+block[0], 4+block[-1])
                exponent[block+field] = 2+sum(block)
            extra = (9,) if n % 2 else (8, 9)
            update = {active+extra: -13}
            exp_before = exp_nil(exponent)
            exp_after = exp_nil(add(exponent, update))
            self.assertEqual(add(exp_after, scale(-1, exp_before)), update)
            # A nonlinear step of the exponent has the same proper inputs.
            def nonlinear(p):
                return add(wedge(p, p), scale(2, wedge(p, p, p)))
            self.assertEqual(nonlinear(add(exponent, update)), nonlinear(exponent))
            direct = {}
            for blocks in partitions(active):
                word = ()
                number = 1
                for block in blocks:
                    key, value = next((w, x) for w, x in exponent.items()
                                      if tuple(i for i in w if i < 4) == block)
                    word += key
                    number *= value
                direct = add(direct, {tuple(sorted(word)): sign(word)*number})
            cut = {w: v for w, v in exp_before.items() if w[:n] == active}
            self.assertEqual(cut, direct)
            field_product = wedge(*(wedge(gen(i), gen(i+4)) for i in active))
            self.assertEqual(scale((-1)**(n*(n-1)//2), field_product),
                             {active+tuple(i+4 for i in active): 1})

    def test_substitution_overlaps_and_parity(self):
        # Source blocks of either parity are represented by even or odd
        # exterior monomials on disjoint supports. A repeated slot kills both.
        for bits in product(range(2), repeat=4):
            blocks = [tuple(range(2*i, 2*i+2-b)) for i, b in enumerate(bits)]
            for order in permutations(range(4)):
                source = tuple(j for i in order for j in blocks[i])
                self.assertEqual(sign(source), sign(tuple(i for i in order if bits[i])))
            polys = [wedge(*(gen(i) for i in block)) for block in blocks]
            for i, j, k in product(range(4), repeat=3):
                expr = wedge(polys[i], polys[j], polys[k])
                self.assertEqual(bool(expr), len({i, j, k}) == 3)
            for split in partitions(tuple(range(4))):
                original = wedge(*polys)
                daughters = [wedge(*(polys[i] for i in part)) for part in split]
                perm = tuple(i for part in split for i in part if bits[i])
                self.assertEqual(wedge(*daughters), scale(sign(perm), original))

    def test_cancel_numbers_prior_to_bounds(self):
        # Two groups, internal numbers at the old centers and numbers
        # from transport to the single root. A mixed number must survive.
        old = {(0, 1): 1001, (2, 3): -700, (0, 1, 2, 3): 404}
        moved = {(0, 1): -985, (0, 3): 105, (0, 1, 2, 3): -237}
        reflected = {tuple(7-i for i in reversed(w)): sign(tuple(reversed(w)))*v
                     for w, v in add(old, moved).items()}
        cross = {(0, 4): -11, (1, 2, 5, 7): 17}
        external = {(0, 8): 7, (4, 9): -8, (2, 3, 6, 7): 3}
        raw = exp_nil(add(old, moved, reflected, cross, external))
        cancel = exp_nil(scale(-1, add(old, moved, reflected)))
        expected = exp_nil(add(cross, external))
        self.assertEqual(wedge(cancel, raw), expected)
        self.assertEqual(expected[(0, 4)], -11)
        self.assertNotEqual(wedge(exp_nil(scale(-1, add(old, reflected))), raw), expected)
        self.assertNotEqual(wedge(exp_nil(scale(-1, add(moved, reflected))), raw), expected)
        nonnegative = lambda p: {w: abs(x) for w, x in p.items()}
        self.assertGreater(wedge(nonnegative(cancel), nonnegative(raw))[(0, 1)], 0)
        self.assertNotIn((0, 1), expected)

    def test_partition_powers(self):
        for n in range(1, 7):
            for dims in combinations_with_replacement((6, 7, 8, 9, 13, 18), n):
                w = 4 + sum(F(d, 2)-4 for d in dims)
                b = max(5, ceil(w))
                top = b+F(sum(dims) % 2, 2)
                self.assertGreaterEqual(top, w)
                self.assertEqual(sum(4-F(d, 2) for d in dims), 4-w)
                kappa = F(1, 8*n)
                exponent = -top-F(3, 4)+F(1, 8)+n*kappa
                self.assertEqual(exponent, -top-F(1, 2))
                self.assertLessEqual(4+w-4+exponent, -F(1, 2))
                for r in (1, 2, 5):
                    # Use squared scale ratios to test the half powers.
                    e = sum(d-8 for d in dims)
                    self.assertEqual(F(3)**(-e)*F(3*r)**e, F(r)**e)
            for m in range(2, n+1):
                for b in (5, 7, 12):
                    for bits in product(range(2), repeat=m):
                        theta = [b+F(bit, 2)+F(3, 4) for bit in bits]
                        target = b+F(sum(bits) % 2, 2)+F(3, 4)
                        self.assertGreaterEqual(sum(theta)-target, b+F(1, 4))
                        self.assertGreaterEqual(sum(theta)-F(m, 8)-target+F(1, 8),
                                                b+F(1, 8))
        for w, d, excess in product(range(6, 17), range(5), range(3)):
            h = F(w, 2)+d
            self.assertEqual(4-h+d, 4-F(w, 2))
            self.assertLessEqual(4-(h+excess)+d, 4-F(w, 2))

    def test_replacement_induction(self):
        for n in range(2, 7):
            atoms = tuple(range(n))
            for choice in subsets(atoms):
                for blocks in partitions(choice):
                    for keep in product(range(2), repeat=len(blocks)):
                        left = n-len(choice)
                        length = left+sum(keep)
                        self.assertLessEqual(length, n)
                        if length == n:
                            self.assertTrue(all(len(block) == 1 for block in blocks))
                            self.assertTrue(all(keep))
                            self.assertGreaterEqual(sum(keep)+int(left > 0), 2)
                        self.assertLess(left, n)
        # Four-dimensional root count for lattice translates of each
        # connected shape. A tree contains a path to the first center.
        basis = tuple(product((0, 1), repeat=4))
        for sites in product(basis, repeat=3):
            distance = lambda x, y: sum((i-j)**2 for i, j in zip(x, y, strict=True))
            edges = [(i, j) for i in range(3) for j in range(i)
                     if distance(sites[i], sites[j]) <= 1]
            if len(edges) >= 2:
                self.assertLessEqual(max(distance(x, sites[0]) for x in sites), 4)
            else:
                self.assertTrue(any(all(i not in pair for pair in edges) for i in range(3)))

    def test_integer_moments(self):
        a = ((2, 4, -1), (1, -2, 1), (-3, 6, -3))
        b = mm(transpose(a), a)
        self.assertNotEqual(b, mm(a, transpose(a)))
        for v in ((1, -3, 0), (1, 0, 0), (-2, 3, 4), (2, -3, -8), (0, 0, 0)):
            moments = [dot(v, v)]
            x = v
            for length in range(1, 19):
                x = mv(b, x)
                moments.append(dot(v, x))
                self.assertLessEqual(moments[1]**length, moments[0]**(length-1)*moments[-1])
                if length > 1:
                    self.assertLessEqual(moments[-2]**2, moments[-1]*moments[-3])
                for m in range(1, 7):
                    if length % m:
                        continue
                    # At odd m adjacent cells start with different factors.
                    word = [transpose(a), a]*length
                    cells = [mm(*word[i:i+m]) for i in range(0, len(word), m)]
                    self.assertEqual(len(cells), 2*length//m)
                    self.assertEqual(dot(v, mv(mm(*cells), v)), moments[-1])
        for cells in (2, 4, 8, 10):
            self.assertEqual(F(cells**4)*F(2, cells**4)/2, 1)

    def test_heat_order_adjoint_and_charge(self):
        q = ((0, 0, 0), (0, 0, 1), (0, 0, 0))
        p = transpose(q)
        energy = diag((0, 1, 1))
        self.assertEqual(madd(mm(q, p), mm(p, q)), energy)
        self.assertEqual(mm(q, q), mscale(0, energy))

        def delta(row, x, bit):
            return madd(mm(row, x), mscale(-(-1)**bit, mm(x, row)))

        for bit in range(2):
            x = tuple(tuple((3*i-j+1)*int((int(i == 2)+int(j == 2)) % 2 == bit)
                            for j in range(3)) for i in range(3))
            for a, b in product(range(1, 6), repeat=2):
                op = mm(heat(a), x, heat(b))
                self.assertEqual(transpose(op), mm(heat(b), transpose(x), heat(a)))
                for u in range(1, min(a, b)+1):
                    inner = mm(heat(a-u), x, heat(b-u))
                    self.assertEqual(mm(heat(u), inner, heat(u)), op)
                for row in (q, p):
                    self.assertEqual(delta(row, op, bit), mm(heat(a), delta(row, x, bit), heat(b)))
                self.assertEqual(madd(delta(q, delta(p, op, bit), 1-bit),
                                      delta(p, delta(q, op, bit), 1-bit)), delta(energy, op, 0))
                partner = mm(heat(3), transpose(x), heat(1))
                self.assertEqual(mm(op, partner), mm(heat(a), x, heat(b+3), transpose(x), heat(1)))

    def test_offsets_and_time_margins(self):
        # Half-cell units. Check the existence of a common grid offset at
        # several profiles and the ceiling in Tempered, including exact ties.
        for p in range(1, 6):
            for b in range(1, 4):
                side = p*(b+4)+1
                for shift in range(side):
                    starts = [shift*(i+1)-side*i*i for i in range(p)]
                    free = [j for j in range(side)
                            if all(1 < (x-j) % side < side-b-1 for x in starts)]
                    self.assertGreater(len(free), 0)
        for numerator in range(4, 129):
            s = F(numerator, 8)
            side = F(3**8, 2)
            m = ceil(side/s)
            self.assertTrue(0 <= s-side/m <= s*s/side < F(1, 8))

    def test_invariant_preparation(self):
        # Sector j has one invariant direction. A supported null endpoint
        # is tested separately by exact interval integration below.
        op = ((2, -3, 1), (4, -5, 2), (3, 1, -2))
        vacuum = (1, 0, 0)
        for j in range(1, 10):
            eps = F(1, 2**j)
            for diff in ((F(3, 5), F(4, 5), 0), (0, 0, 1), (-1, 0, 0)):
                w = vadd(vacuum, vmul(eps, diff))
                state = mv(heat(3*j-1), w)
                error = sub(state, vacuum)
                self.assertLessEqual(dot(error, error), eps**2)
                self.assertLessEqual((dot(state, mv(op, state))-op[0][0])**2,
                                     (2+eps)**2*eps**2*sum(dot(v, v) for v in op))
                for k in range(4):
                    image = mv(diag((1, 2**k, 2**k)), error)
                    self.assertLessEqual(dot(image, image),
                                         max(1, F(2**k, 2))**2*eps**2)
        # Uniform probability on [0,1]. Restricted support K'=[1/4,1],
        # minimum at 1/4. Average x^k on the intersection, exactly.
        left = F(1, 4)
        for j in range(1, 21):
            right = min(1, left+F(1, j))
            mass = right-left
            self.assertGreater(mass, 0)
            for k in range(1, 8):
                avg = (right**(k+1)-left**(k+1))/((k+1)*mass)
                self.assertLessEqual(abs(avg-left**k), right**k-left**k)
                self.assertLessEqual(right**k-left**k, F(k, j))

    def test_finite_nets_and_uniform_orders(self):
        for p, d in product(range(1, 9), range(6, 22)):
            delta = max(F(d, 2), F(7, 2))
            order = max(5, 4+ceil(p*max(0, delta-4)))
            single = order+1+ceil(delta)
            r = p*single+4*p+2
            self.assertGreater(r-p*single, 4*p)
            for exterior_length in (1, 3, 8, 50):
                groups = [(p, F(d, 2))]+[(1, F(7, 2))]*exterior_length
                self.assertEqual(max(n for n, _ in groups), p)
                self.assertEqual(max(w for _, w in groups), delta)
        # Use unrelated operator bounds for the two choices of nets.
        for j in range(1, 10):
            eps = F(1, 2**j)
            total = F(0)
            for c in (j**4+3, 3**j+19):
                radius = eps/(4*c+1)
                restored = eps/2+2*c*radius
                self.assertLess(restored, eps)
                total += restored
            self.assertLess(total, 2*eps)


if __name__ == "__main__":
    unittest.main(verbosity=2)
