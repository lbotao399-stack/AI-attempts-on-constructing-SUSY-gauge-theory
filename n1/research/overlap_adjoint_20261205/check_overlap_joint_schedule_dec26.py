"""Finite exact checks for the measured and local adjoint overlap hierarchy.

Run with Python 3.13 or later. This checks the cited files and finite
algebra and incidence, without certifying any uniform analytic bound.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from math import ceil, comb, prod
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_joint_schedule_contacts_dec26.md": "24bc7c181e95df09246f538a18e4f703027665f6",
    "overlap_joint_schedule_contacts_review_dec26.md": "d27bdedda1f0a48139573f7706484bab2b87313f",
    "overlap_joint_schedule_halves_dec26.md": "9488b30ffc1686bfc4ad72498be5cf0289237307",
    "overlap_joint_schedule_halves_review_dec26.md": "c45da830dad375109fdad5e568e314cd219a57e3",
    "overlap_joint_schedule_limits_dec26.md": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "overlap_joint_schedule_limits_review_dec26.md": "899c7cfcb8e72978c5d75d94b796cc761022a85b",
    "overlap_joint_schedule_local_dec26.md": "b2fa9955f2a05b98345fa2e6112b989148dfae21",
    "overlap_joint_schedule_local_review_dec26.md": "ccd1d891fa6e712bc0f0c8f01d4926c4840b0b62",
    "overlap_joint_schedule_offsets_dec26.md": "bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b",
    "overlap_joint_schedule_offsets_review_dec26.md": "d220a940d40881d39e7f56c2e9135344fa2d61d6",
    "overlap_joint_schedule_ordinary_dec26.md": "661f48fbbcb25b807c71b6268f17e5e6370aefa1",
    "overlap_joint_schedule_ordinary_review_dec26.md": "37bbfc29954836c7a3a76864c7a362571736e7ce",
    "overlap_joint_schedule_passage_dec26.md": "38643b7d3b4d7afff33f193983795526fad3569c",
    "overlap_joint_schedule_passage_review_dec26.md": "defe24f3913d5dc6f530917465efc6f4bff2a2f0",
    "overlap_joint_schedule_sewing_dec26.md": "599d8226d8e7f5990d673531c3631825515b9c8b",
    "overlap_joint_schedule_sewing_review_dec26.md": "4f2f8193abd123c8edcc7f92c20ada31c38bb7d4",
    "overlap_joint_schedule_table_dec26.md": "e740066ac9bbe1c41b68ec70286c9397fefc5486",
    "overlap_joint_schedule_table_review_dec26.md": "d1966f020a6be6d7738606de2befec84b839c0c0",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_joint_schedule_variation_review_dec26.md": "4747b1a60fbf1ec89600c6d3f5d434a9c73f8b61",
    "overlap_joint_schedule_volume_dec26.md": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "overlap_joint_schedule_volume_review_dec26.md": "da254cf48a504f39bc1c4f6a112e3db8af374316",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def transpose(a):
    return tuple(zip(*a, strict=True))


def scale(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def mul(a, b, *rest):
    columns = transpose(b)
    c = tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                    for col in columns) for row in a)
    return mul(c, *rest) if rest else c


def block(a, b, c, d):
    return tuple(x+y for x, y in zip(a+c, b+d, strict=True))


I = ((1, 0), (0, 1))
O = scale(0, I)
J = ((0, 1), (-1, 0))
I4 = block(I, O, O, I)
O4 = scale(0, I4)
C = block(scale(-1, J), O, O, J)
CI = scale(-1, C)


def strata():
    # (name, D, nonzero occupied-pair coefficients in plus/minus order)
    yield "empty", block(O, O, O, I), {(): 1}
    yield "filled", block(I, O, O, O), {(0, 1, 2, 3): 1}
    for c, s in ((0, 1), (1, 0), (F(3, 5), F(4, 5)), (F(12, 13), -F(5, 13))):
        d = block(scale(c*c, I), scale(c*s, I), scale(-c*s, I), scale(c*c, I))
        yield f"mixed-{c}", d, {(0, 1): c*c, (0, 3): c*s,
                                (1, 2): -c*s, (2, 3): s*s}


def wedge(a, b):
    # Tuple indices in ascending source order, with Berezin variables last.
    out = defaultdict(int)
    for u, x in a.items():
        for v, y in b.items():
            if not set(u).isdisjoint(v):
                continue
            sign = (-1)**sum(i > j for i in u for j in v)
            out[tuple(sorted(u+v))] += sign*x*y
    return {k: v for k, v in out.items() if v}


def quadratic(terms):
    # Each bilinear is even and square zero, including the source-field terms.
    out = {(): 1}
    for i, j, x in terms:
        if x:
            out = wedge(out, {(): 1, (i, j): x})
    return out


def phi(occupied, rows):
    """Apply X=(a2*, -a1*, a3, a4) to the actual paired ket."""
    out = defaultdict(int)
    for k in (0, 2, 4):
        for word in combinations(range(4), k):
            coeff = 0
            for state, weight in occupied.items():
                present = set(state)
                for slot in reversed(word):
                    pos = (1, 0, 2, 3)[slot]
                    if (pos in present) == (slot < 2):
                        weight = 0
                        break
                    weight *= (-1)**((slot == 1) + sum(j < pos for j in present))
                    present.symmetric_difference_update((pos,))
                if present == {0, 1}:
                    coeff += weight
            sub = {(): coeff}
            for j in word:
                sub = wedge(sub, {(i+2,): row[j] for i, row in enumerate(rows)})
            for u, value in sub.items():
                out[u] += value
    return {k: v for k, v in out.items() if v}


def contacts(d, occupied, sizes):
    a = F(1, 9)
    f = scale(3, ((1, 0, 1, -1), (0, 1, 2, 0)))
    v = ((1, 1, 0, 0), (0, -1, 1, 0), (0, 0, 0, 1))
    b = ((1, 0, 0, 1), (0, 1, -1, 0), (0, 0, 1, 1))
    rows = scale(F(1, 3), v)+b
    bare = mul(C, d)
    fields = mul(f, d)+rows
    self_pair = mul(f, d, CI, transpose(f))
    mixed = mul(f, CI, transpose(rows))
    ordinary = mul(rows, CI, transpose(rows))
    noise = mul(v, CI, transpose(v))
    birth = [(i+2, j+2, a*sum(3**k for k in range(min(sizes[i], sizes[j])))
              * noise[i][j]) for i, j in combinations(range(3), 2)]
    # Direct Berezin integral at fixed links. The paired basis orientation
    # is Pf(C)=-1 on this block (Words §2). Never divide by Pf(CD).
    q = [(i+8, j+8, bare[i][j]) for i, j in combinations(range(4), 2)]
    q += [(i, j+8, fields[i][j]) for i in range(8) for j in range(4)]
    q += [(0, 1, -self_pair[0][1])]
    direct = {u[:-4]: -x for u, x in quadratic(q+birth).items()
              if u[-4:] == (8, 9, 10, 11)}
    # Reconstruct from the centered ket, then restore the three incident blocks.
    base = [(i, j+2, mixed[i][j]) for i in range(2) for j in range(3)]
    base += [(i+2, j+2, ordinary[i][j]) for i, j in combinations(range(3), 2)]
    base += [(i+2, j+2, a*(min(3**sizes[i], 3**sizes[j])-1)*noise[i][j]/2)
             for i, j in combinations(range(3), 2)]
    incident = [(i, j+2, mixed[i][j]) for i in range(2) for j in range(3, 6)]
    incident += [(i+2, j+2, ordinary[i][j])
                 for i, j in combinations(range(6), 2) if j >= 3]
    centered = wedge(quadratic(base), phi(occupied, rows))
    return direct, centered, incident


def realify(a, b=O4):
    """Complex matrix a+i b on real and imaginary parts."""
    return block(a, scale(-1, b), b, a)


def conjugate(a):
    sign = block(I4, O4, O4, scale(-1, I4))
    return mul(sign, a, sign)


def spin_matrices():
    x = ((0, 1), (1, 0))
    z = ((1, 0), (0, -1))
    return (realify(O4, block(O, x, scale(-1, x), O)),
            realify(block(O, J, scale(-1, J), O)),
            realify(O4, block(O, z, scale(-1, z), O)),
            realify(block(O, I, I, O)))


def parity(word):
    return (-1)**sum(a > b for a, b in combinations(word, 2))


def compose(a, b):
    return tuple(a[j] for j in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def parent(site, width):
    """Return a vertex's next distinct ancestor in a ternary cell."""
    stride = 1
    while stride < width and all(i % (3*stride) == 0 for i in site):
        stride *= 3
    if stride == width:
        return None
    return tuple(i-i % (3*stride) for i in site)


def cycles(target):
    seen = set()
    result = []
    for i in range(len(target)):
        active = []
        while i is not None and i not in seen:
            if i in active:
                result.append(active[active.index(i):])
                break
            active.append(i)
            i = target[i]
        seen.update(active)
    return result


class Joint(unittest.TestCase):
    def test_proof_dependencies(self):
        self.assertEqual(len(PINS), 22)
        checked = 0
        for file, digest in PINS.items():
            path = ROOT / file
            self.assertEqual(blob(path), digest, file)
            doc = path.read_text(encoding="utf-8")
            self.assertIn("693327be07b624cd7c98344da10f6c6bab533fbb", doc)
            if "_review_" in file:
                self.assertIn(PINS[file.replace("_review_", "_")], doc)
                self.assertRegex(doc, r"/root/(?:heat_audit|folded_review)")
                continue
            pins = re.findall(r"^\* \[.*?\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*\.",
                              doc, re.M)
            self.assertGreater(len(pins), 0)
            self.assertEqual(len(pins), len(re.findall(r"^\* \[", doc, re.M)))
            for name, pin in pins:
                self.assertEqual(blob(ROOT/name), pin, (file, name))
            checked += len(pins)
        self.assertEqual(checked, 183)

    def test_berezin_all_ranks(self):
        for name, d, occupied in strata():
            self.assertEqual(transpose(mul(C, d)), scale(-1, mul(C, d)))
            for sizes in ((0, 0, 0), (0, 1, 2), (3, 1, 3), (3, 3, 3)):
                with self.subTest(name=name, exponents=sizes):
                    bare, centered, incident = contacts(d, occupied, sizes)
                    self.assertTrue(bare)
                    self.assertEqual(bare, wedge(quadratic(incident), centered))
                    cancel = [(i, j, -x) for i, j, x in incident]
                    self.assertEqual(wedge(quadratic(cancel), bare), centered)
                    self.assertEqual(() in bare, name not in ("empty", "filled", "mixed-0"))
                    self.assertTrue(all(len(k) % 2 == 0 for k in bare))
                    if name == "mixed-0":
                        self.assertEqual(min(map(len, bare)), 4)
                        self.assertFalse(any(i < 2 for u in bare for i in u))
                    if name == "mixed-1":
                        # Omitting any full incident block must be detected.
                        for block_id in range(3):
                            keep = [(i, j, x) for i, j, x in incident
                                    if ((i >= 2) + (i >= 5)) != block_id]
                            self.assertNotEqual(wedge(quadratic(keep), centered), bare)

    def test_spin_axes_and_contacts(self):
        g = spin_matrices()
        c, ci = realify(C), realify(CI)
        for mu, gamma in enumerate(g):
            self.assertEqual(transpose(gamma), gamma)
            for nu, h in enumerate(g):
                self.assertEqual(mul(gamma, h),
                                 realify(I4) if mu == nu else scale(-1, mul(h, gamma)))
            s = mul(c, gamma)
            self.assertEqual(conjugate(transpose(s)), s)
            self.assertEqual(mul(conjugate(s), s), realify(I4))
            self.assertEqual(mul(s, ci, s), c)
            for _, d, _ in strata():
                # The real transpose of realify(D) is realify(D dagger).
                image = mul(gamma, transpose(realify(d)), gamma)
                self.assertEqual(mul(conjugate(image), s), mul(s, realify(d)))
                self.assertEqual(mul(s, realify(d), ci, s),
                                 scale(-1, conjugate(mul(image, ci))))

    def test_open_output_and_field_order(self):
        self.assertEqual(wedge({(1,): 1}, {(0,): 1}), {(0, 1): -1})
        self.assertEqual(wedge({(0, 2): 1}, {(1, 3): 1}), {(0, 1, 2, 3): -1})
        for k, r in product(range(10), repeat=2):
            inserted = tuple(range(k))
            outputs = tuple(range(k, k+r))
            self.assertEqual(parity(outputs+inserted), (-1)**(k*r))
            self.assertEqual((k + k*(k-1)) % 4, k % 2)
        for n in range(10):
            for blocks in product(range(3), repeat=n):
                # 0 elementary, 1 inserted, 2 retained. All are odd here.
                group = [tuple(i for i, b in enumerate(blocks) if b == j)
                         for j in range(3)]
                e, k, r = group
                order = e+r+k
                self.assertEqual(parity(order)*(-1)**(len(r)*len(k)), parity(e+k+r))
                # Move each source left past the preceding letters, then sort.
                alternating = tuple(x for i in order for x in (i, n+i))
                self.assertEqual(parity(alternating)*parity(order),
                                 parity(order)*(-1)**(n*(n-1)//2))
                if len(e) % 2 == 0:
                    # Grouping the reflected block after full reversal.
                    reversed_e = tuple(reversed(e))
                    residual = tuple(i for i in range(n) if i not in e)
                    self.assertEqual(parity(reversed_e+tuple(reversed(residual))),
                                     parity(e+residual)*(-1)**(len(e)//2)
                                     * (-1)**(len(residual)*(len(residual)-1)//2))

    def test_endpoint_forest(self):
        for width in (3, 9):
            zero = (0,)*4
            for vertex in product(range(width), repeat=4):
                edge = vertex
                steps = 0
                while edge != zero:
                    ancestor = parent(edge, width)
                    self.assertIsNotNone(ancestor)
                    self.assertLess(sum(ancestor), sum(edge))
                    self.assertTrue(all(y <= x for x, y in zip(edge, ancestor)))
                    if vertex.count(0) == 3:
                        self.assertTrue(all(x or y == 0 for x, y in zip(vertex, ancestor)))
                    steps += 1
                    edge = ancestor
                self.assertLessEqual(steps, 1 if width == 3 else 2)
            self.assertIsNone(parent(zero, width))

    def test_incident_group_rotations(self):
        # A finite noncommuting group checks the exact leaf integration.
        # Root and one extra endpoint are fixed. Two leaves share one parent.
        group = tuple(permutations(range(3)))
        identity = group[0]
        u, v, w, z = (group[i] for i in (1, 2, 3, 5))
        self.assertNotEqual(compose(u, v), compose(v, u))
        law = Counter()
        chain = compose(u, v)
        for a, b, c in product(group, repeat=3):
            first = compose(u, inverse(a))
            last = compose(a, v)
            side = compose(compose(a, w), inverse(b))
            leaf = compose(compose(a, z), inverse(c))
            self.assertEqual(compose(first, last), chain)
            self.assertEqual(compose(side, inverse(side)), identity)
            law[first, side, leaf] += 1
        self.assertEqual(law, Counter(product(group, repeat=3)))
        # Adjacent one-bond read may be the whole short product. Using
        # the original reversed bond is necessary to preserve the constraint.
        short_law = Counter()
        for a, b in product(group, repeat=2):
            short = compose(u, inverse(a))
            long_part = compose(a, b)
            short_law[short, long_part] += 1
            self.assertEqual(compose(inverse(short), compose(short, long_part)),
                             long_part)
        self.assertEqual(short_law, Counter(product(group, repeat=2)))

    def test_two_placements(self):
        count = 0
        for h in (3, 9, 27):
            m = 3*h
            length = 32*m
            # Integer coordinates in microscopic units. 2q and 2q_N are odd.
            for j in range(m):
                twice = 2*j+1
                v = (twice-m)//2
                self.assertEqual(m+2*v, twice)
                for level in (1, 3, h, m):
                    self.assertEqual(((twice-2*v)//level) % 2, 1)
                    self.assertEqual((twice-2*v) % level, 0)
                residues = set()
                for x in range(6*h, 10*h):
                    reflected = (twice-x) % length
                    self.assertEqual((twice-reflected) % length, x)
                    self.assertEqual((reflected-twice) % h, (-x) % h)
                    residues.add((reflected+x) % h)
                self.assertEqual(residues, {twice % h})
                # Complete the occupied cells with a layer at either end.
                cells = set(range(5*h, 11*h+1))
                negative = {(twice-x) % length for x in cells}
                self.assertTrue(cells.isdisjoint(negative))
                for step in range(1, h):
                    left, right = step, h-step
                    split = (twice-7*h-step) % length
                    self.assertNotEqual((split-twice) % h, 0)
                    for threshold in range(1, (h+1)//2):
                        self.assertLessEqual((left < threshold)+(right < threshold), 1)
                    count += (step == 1)
        self.assertEqual(count, 117)

    def test_cell_and_seam(self):
        for m in (1, 3, 9, 27):
            n = 32*m
            for twice in range(1, 2*m, 2):
                shift = (twice-m)//2
                for x in range(n):
                    wraps, reflected = divmod(twice-x, n)
                    back, original = divmod(twice-reflected, n)
                    self.assertEqual(original, x)
                    self.assertEqual((wraps+back) % 2, 0)
                    self.assertEqual((m-(x-shift)+shift) % n, reflected)
                    self.assertEqual((wraps*12) % 2, 0)
            # A translated scalar coefficient changes, its averaged exponential
            # is computed using the mean in the logarithm for two even labels.
            values = [(i*i+2*i, 3*i-1, i*i*i) for i in range(m)]
            average = tuple(F(sum(row), m) for row in transpose(tuple(values)))
            for shift in range(m):
                shifted = [values[(i-shift) % m] for i in range(m)]
                self.assertEqual(tuple(F(sum(row), m) for row in transpose(tuple(shifted))),
                                 average)
                x, y, z = shifted[0]
                p, q, r = average
                # exp(D) times exp(K) on the product of two singletons.
                self.assertEqual(z+x*y+(r-z)+(p-x)*(q-y)+(p-x)*y+(q-y)*x, r+p*q)
            if m > 1:
                self.assertNotEqual(F(sum(z+x*y for x, y, z in values), m),
                                    average[2]+average[0]*average[1])

    def test_noisy_widths(self):
        for k, l, depth in product(range(6), repeat=3):
            if max(k, l) > depth:
                continue
            a = F(1, 32*3**depth)
            u, v = sorted((3**k, 3**l))
            expected = sum((a*3**j for j in range(min(k, l))), F())
            self.assertEqual(expected, min(a*u, a*v)/2-a/2)
            # A smaller cell pairs at equal corners once per larger cell.
            n = 32*3**depth
            common = sum(x % v == 0 for x in range(0, n, u))
            self.assertEqual((common*u*a)**4, F(u, v)**4)
            self.assertEqual((n//u)**4*(a*u)**8, (a*u)**4)

    def test_powers_and_deletions(self):
        epsilon = F(1, 10**9)
        p, s = F(3, 2)-epsilon, F(6, 5)
        self.assertLess(2*p*s, 4)
        self.assertGreater(F(1, 2)-(2-p)/8, F(2, 5))
        self.assertEqual(F(2, 5)*F(7, 8)-F(3, 16), F(13, 80))
        self.assertEqual(3*(F(1, 8)-F(1, 20))/32*(1-1/s), F(9, 7680))
        self.assertGreater(F(9, 7680)-epsilon, F(1, 2000))
        self.assertGreaterEqual(-1+F(24, 5)-F(4, 20), F(7, 2))
        self.assertEqual(F(21, 10)-F(6, 5), F(9, 10))
        self.assertEqual(F(21, 5)-4, F(1, 5))
        for b in range(512):
            delta = F(1, 24000*(b+2))
            self.assertGreater(F(1, 3000)-b*delta, F(1, 4000))
            self.assertGreater(F(4, 5)-b*delta, F(1, 4000))
            self.assertGreater(1-(b+2)*delta, F(1, 4000))
            self.assertEqual(12+b-(b+18), -6)
        # Each arrow denotes a near-path test or a terminal event. One
        # deletion per directed cycle must preserve at least half the tests.
        for n in range(1, 6):
            choices = [[None]+[j for j in range(n) if i != j] for i in range(n)]
            for arrows in product(*choices):
                components = cycles(arrows)
                cut = list(arrows)
                for cycle in components:
                    self.assertGreaterEqual(len(cycle), 2)
                    cut[cycle[0]] = None
                self.assertEqual(cycles(cut), [])
                self.assertGreaterEqual(2*(n-len(components)), n)

    def test_actual_four_and_six_runs(self):
        def path(start, end, six, p):
            x = list(start)
            d = [u-v for u, v in zip(end, start)]
            if six:
                runs = [(1, d[1]), (2, d[2]), (0, d[0]-p), (3, d[3]-p),
                        (0, p), (3, p)]
            else:
                runs = list(enumerate(d))
            out = []
            for axis, length in runs:
                self.assertGreaterEqual(length, 0)
                for _ in range(length):
                    out.append((tuple(x), axis))
                    x[axis] += 1
            self.assertEqual(tuple(x), end)
            return out

        origin = (0, 0, 0, 0)
        for six, p in product((False, True), (1, 2, 3)):
            first = int(six)
            for shifts in product((0, 9, 18), repeat=4):
                end = tuple(i+5 for i in shifts)
                a = path(origin, end, six, p)
                b = path(shifts, end, six, p)
                while a and b and a[-1] == b[-1]:
                    a.pop()
                    b.pop()
                straight = all(x == 0 for j, x in enumerate(shifts) if j != first)
                self.assertEqual(not b and all(axis == first for _, axis in a), straight)
                if straight:
                    self.assertEqual(len(a), shifts[first])
                for mu in range(4):
                    def reverse_axis(edge):
                        site, axis = edge
                        return (tuple(37-x-(axis == mu) if i == mu else x
                                      for i, x in enumerate(site)), axis)
                    self.assertEqual([reverse_axis(reverse_axis(edge)) for edge in a], a)

    def test_polynomial_support(self):
        # Square of the truncated polynomial times (1-z) has constant
        # coefficient one and no other coefficient through degree R.
        for r in range(33):
            c = [F(comb(2*j, j), 4**j) for j in range(r+1)]
            self.assertLessEqual(max(c), 1)
            square = [sum(c[j]*c[k-j] for j in range(k+1)) for k in range(r+1)]
            self.assertEqual(square, [F(1)]*(r+1))
            z = F(511, 512)
            self.assertEqual(z**(r+1)/(2*(1-z)), 256*z**(r+1))
        for n in range(9, 2049):
            self.assertLess(2*(n//16)+1, F(n, 4))

    def test_joint_seminorm_and_exponents(self):
        for q in range(1, 13):
            for p in range(q+1):
                for dim in (F(3), F(7, 2), F(9, 2), F(11), F(83, 2)):
                    order = max(5, 4+ceil(p*max(0, dim-4)))
                    m = order+1+ceil(dim)
                    r = (m+4)*q+2
                    self.assertEqual(4*q-1+m*q-r, -3)
                    self.assertGreaterEqual(order, 4+p*(dim-4))
        for ratios in ((3, 3, 9), (3, 9, 81), (9, 9, 27, 27, 81)):
            for s in range(len(ratios)):
                scale_ratio = prod(ratios[s:])
                for i in range(1+sum({3: 1, 9: 2, 27: 3, 81: 4}[x] for x in ratios[s:])):
                    self.assertEqual(scale_ratio % 3**i, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
