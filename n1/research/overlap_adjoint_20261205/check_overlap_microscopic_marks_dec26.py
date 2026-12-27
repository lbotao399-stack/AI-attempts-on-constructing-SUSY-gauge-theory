"""Exact finite tests for microscopic current marks, 26 December 2026.

Run with python3 -I -B -W error check_overlap_microscopic_marks_dec26.py.
Only the Python standard library is needed. These tests do not certify the
conditional analytic estimates, limit comparisons, Ward identities or a gap.
"""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_microscopic_marks_auxiliary_dec26.md": "b2eb6e8d4745de6cc28f2c7686f3659e166df2ad",
    "overlap_microscopic_marks_auxiliary_review_dec26.md": "cae28a64d12fec8b4bea5c94d184ce74481fc1d2",
    "overlap_microscopic_marks_block_dec26.md": "c59bd402aae03b0d063e9504350be1bb5e587fdd",
    "overlap_microscopic_marks_block_review_dec26.md": "6f39229c7d07cdf0e7978d00af43335fb1e5a950",
    "overlap_microscopic_marks_exchange_dec26.md": "99fcd470bc5b7c7757f1745d07e88af527def71b",
    "overlap_microscopic_marks_exchange_review_dec26.md": "c889efb2f390fce215de189d3ddc9b7658a0bc66",
    "overlap_microscopic_marks_graph_dec26.md": "634e9b24acb79b9589793c1cc9b97306c9a27d8e",
    "overlap_microscopic_marks_graph_review_dec26.md": "894ff43d94c24e53c4d0252b5a77d26749236803",
    "overlap_microscopic_marks_paired_dec26.md": "ab01574607e252b655977924dda45d43c00c6ace",
    "overlap_microscopic_marks_paired_review_dec26.md": "f1738d49f3c56f027ebd13cbf8df7568cf0afe88",
    "overlap_microscopic_marks_passage_dec26.md": "a77fcfe5a7fd0940fa4e20453389234f87b0aa31",
    "overlap_microscopic_marks_passage_review_dec26.md": "45751bbcd34e80ef538f1ba22bd8b51b3a3cc93e",
    "overlap_microscopic_marks_paths_dec26.md": "81a2c532adc7f1fc7f9876c390b4c3911c732cd9",
    "overlap_microscopic_marks_paths_review_dec26.md": "0191f08efc36ffccbee55430af7e2b01fe7c28cc",
    "overlap_microscopic_marks_transport_dec26.md": "286cb32a18c186b232083936c10b49cb99eee797",
    "overlap_microscopic_marks_transport_review_dec26.md": "f21e761926ee7c8ad79fca55c33b9f8b4778237f",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sign(word):
    return (-1)**sum(x > y for i, x in enumerate(word) for y in word[i+1:])


def sets(seq):
    for k in range(len(seq)+1):
        yield from combinations(seq, k)


def det(a):
    return sum(sign(p)*prod(a[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(a))))


def transpose(a):
    return tuple(zip(*a, strict=True))


def mm(a, *more):
    for b in more:
        a = tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                        for col in transpose(b)) for row in a)
    return a


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


# Exterior coefficients, in increasing generator order.
def add(*terms):
    result = defaultdict(F)
    for p in terms:
        for word, x in p.items():
            result[word] += x
    return {w: x for w, x in result.items() if x}


def scale(x, p):
    return {w: x*y for w, y in p.items() if x*y}


def gen(i):
    return {(i,): F(1)}


def wedge(*terms):
    out = {(): F(1)}
    for term in terms:
        new = defaultdict(F)
        for left, x in out.items():
            for right, y in term.items():
                word = left+right
                if len(set(word)) == len(word):
                    new[tuple(sorted(word))] += sign(word)*x*y
        out = {w: v for w, v in new.items() if v}
    return out


def exp_nil(p):
    if () in p:
        raise ValueError("expected zero scalar")
    out = term = wedge()
    k = 0
    while term:
        k += 1
        term = scale(F(1, k), wedge(term, p))
        out = add(out, term)
    return out


def replace(p, mapping):
    return add(*(scale(v, wedge(*(mapping.get(i, gen(i)) for i in w)))
                 for w, v in p.items()))


def left(i, p):
    return {w[:w.index(i)]+w[w.index(i)+1:]: (-1)**w.index(i)*x
            for w, x in p.items() if i in w}


def plus(*vectors):
    return tuple(add(*vs) for vs in zip(*vectors, strict=True))


def matvec(a, x):
    return tuple(add(*(scale(v, p) for v, p in zip(row, x, strict=True))) for row in a)


def pair(x, a, y):
    return add(*(wedge(p, q) for p, q in zip(x, matvec(a, y), strict=True)))


def half(x, a):
    return scale(F(1, 2), pair(x, a, x))


def compositions(k, n, allowed):
    if n == 0:
        if k == 0:
            yield ()
        return
    for j in allowed:
        if j > k:
            break
        for rest in compositions(k-j, n-1, allowed):
            yield (j,)+rest


def cycle_lengths(record):
    # Remove every vertex that can already be summed over its endpoint.
    remain = set(range(len(record)))
    while True:
        incoming = {record[i] for i in remain}
        if remain <= incoming:
            break
        remain &= incoming
    cycles = []
    while remain:
        i = min(remain)
        cycle = []
        while i in remain:
            cycle.append(i)
            remain.remove(i)
            i = record[i]
        if i != cycle[0]:
            raise ValueError("expected a permutation on the surviving vertices")
        cycles.append(tuple(cycle))
    return cycles


class MicroscopicChecks(unittest.TestCase):
    def test_versions(self):
        self.assertEqual(len(PINS), 16)
        count = 0
        for filename, digest in PINS.items():
            self.assertEqual(blob(ROOT/filename), digest, filename)
            data = (ROOT/filename).read_text()
            if "_review_dec26" in filename:
                proof = filename.replace("_review_dec26", "_dec26")
                self.assertIn(PINS[proof], data)
                continue
            self.assertEqual(data.count("$$") % 2, 0)
            found = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data)
            self.assertGreaterEqual(len(found), 10)
            for target, pin in found:
                self.assertEqual(blob(ROOT/target), pin, (filename, target))
                count += 1
        print(f"Matched {count} local proof inputs to pinned Git blobs.")

    def test_reserve_selection_and_fourier_cost(self):
        for r in range(1, 6):
            for u in product((F(0), F(1, 7), F(5, 6), F(1)), repeat=r):
                success = 1-prod(1-x for x in u)
                choices = [v*prod(1-x for x in u[:i]) for i, v in enumerate(u)]
                self.assertEqual(sum(choices), success)
                self.assertLessEqual(1-prod(u), sum(1-x for x in u))
                self.assertTrue(all(x >= 0 for x in choices))
        for n in range(2, 80):
            self.assertLessEqual(F(n, n*n-1), F(2, n))
            self.assertEqual(sum(i**3 for i in range(1, n+1)), (n*(n+1)//2)**2)
            # Telescoping upper bound for n^3 n^-8 in the tail.
            self.assertLess(F(1, n**5), (F(1, (n-1)**4)-F(1, n**4))/4)
            for root in range(1, 25):
                beta = root**2
                upper = min(F(n, beta), F(1, root))
                lower = min(F(n*n, beta), F(1))
                self.assertLessEqual(upper, lower)
        for power in (F(1, 1000), F(1), F(7, 3), F(200)):
            self.assertGreater((F(400, 32)-4)*(power+1), power)
            self.assertGreater((8-4)*(power+1), power)
            # Four reserves would give the nonsummable exponent -1.
            self.assertEqual(3-4, -1)
            for cost in range(13):
                self.assertEqual((power+cost+2)-cost-1, power+1)

    def test_shared_walk_reversal_and_nested_contacts(self):
        # Proper rotations with noncommuting products. Include quarter turns.
        rot = [tuple(tuple(s[i]*int(p[i] == j) for j in range(3)) for i in range(3))
               for p in permutations(range(3)) for s in product((-1, 1), repeat=3)
               if sign(p)*prod(s) == 1]
        self.assertEqual(len(rot), 24)
        for i, j in product(range(3), repeat=2):
            self.assertEqual(sum(g[i][j] for g in rot), 0)
            self.assertEqual(sum(g[i][j]**2 for g in rot), 8)
        self.assertTrue(any(mm(g, h) != mm(h, g) for g, h in product(rot, repeat=2)))
        for g, h in product(rot, repeat=2):
            self.assertEqual(mm(g, h, transpose(h), transpose(g)), eye(3))
            self.assertEqual(mm(g, h, transpose(h)), g)
            self.assertEqual(transpose(mm(g, h)), mm(transpose(h), transpose(g)))
        # A common suffix of arbitrary rotations down to each fine site
        # cancels. Sum in physical units before rescaling the two legs.
        a = F(1, 32*3**6)
        for k, j in product(range(1, 7), repeat=2):
            b, c = 3**k, 3**j
            m = min(b, c)
            vol = a**4*m**4
            births = sum(a*3**l for l in range(min(k, j)))
            self.assertEqual(births, a*(m-1)/2)
            self.assertEqual(vol*births+vol*a, vol*a*(m+1)/2)
            if b == c:
                self.assertEqual(vol*births/(a*b)**5, F(b-1, 2*b))
                self.assertEqual(vol*a/(a*b)**5, F(1, b))
            else:
                self.assertNotEqual(births, a*(max(b, c)-1)/2)
        self.assertNotEqual(mm(rot[1], transpose(rot[2])), eye(3))


    def test_two_species_and_rank_defects(self):
        cinv = ((0, -1), (1, 0))
        t = (gen(0), gen(1))
        r = (gen(2), gen(3))
        c = (gen(4), gen(5))
        x = (gen(6), gen(7))
        # Use the same row for both species and both sets of variables.
        # Two noncommuting maps are applied in chronological order.
        s1 = ((2, 1), (3, -5))
        s2 = ((0, 1), (1, 3))
        b = mm(s2, s1)
        self.assertNotEqual(b, mm(s1, s2))
        loss = 0
        for m in (b, ((1, 1), (1, 1)), eye(2)):
            u = matvec(transpose(m), r)
            v = matvec(transpose(m), c)
            if m == b:
                self.assertEqual(u, matvec(transpose(s1), matvec(transpose(s2), r)))
            # Compute the contact twice, by a difference and by identifying
            # the two primed lists only after expanding the exponential.
            direct = add(half(plus(t, u, v), cinv), scale(-1, half(plus(t, v), cinv)))
            up = matvec(transpose(m), (gen(8), gen(9)))
            vp = matvec(transpose(m), (gen(10), gen(11)))
            mixed = pair(vp, cinv, up)
            factors = wedge(exp_nil(pair(t, cinv, up)), exp_nil(mixed),
                            exp_nil(half(up, cinv)))
            self.assertEqual(pair(v, cinv, u), pair(u, cinv, v))
            slots = plus(t, u, v)
            for support in sets((0, 1)):
                # Each single basis ket, including every zero-scalar one.
                phi = wedge(*(slots[i] for i in support))
                want = wedge(exp_nil(direct), phi)
                identify = {8+i: gen(2+i) for i in range(4)}
                self.assertEqual(want, replace(wedge(factors, phi), identify))
                wrong = wedge(exp_nil(add(pair(t, cinv, u), half(u, cinv))), phi)
                loss += wrong != want
            # Adding the physical block and equation terms of Block (2).
            z = v
            full = add(pair(x, cinv, plus(t, r, z)),
                       half(plus(t, r, z), cinv), scale(-1, half(t, cinv)))
            block = add(pair(x, cinv, r), pair(x, cinv, plus(t, z)),
                        pair(t, cinv, plus(r, z)), pair(r, cinv, z),
                        half(r, cinv), half(z, cinv))
            self.assertEqual(exp_nil(full), exp_nil(block))
            self.assertNotEqual(full, add(block, scale(-1, pair(x, cinv, t))))
        self.assertGreater(loss, 0)
        self.assertEqual(wedge(gen(3), gen(3)), {})
        self.assertNotEqual(wedge(gen(3), gen(9)), {})

    def test_clover_and_counterterm_signs(self):
        cinv = ((0, -1), (1, 0))
        tau = gen(0), gen(1)
        fields = gen(2), gen(3)
        for rows in (((1, 2), (3, 2)), ((1, -5), (2, -10)), eye(2)):
            theta = matvec(transpose(rows), tau)
            currents = matvec(rows, fields)
            source = add(*(wedge(a, b) for a, b in zip(tau, currents, strict=True)))
            bilinear = scale(5, wedge(*fields))
            two = add(bilinear, {(): -7})
            exponential = exp_nil(add(source, scale(-1, half(theta, cinv)),
                                      wedge(*tau, two)))
            ordered = scale(-1, left(1, left(0, exponential)))
            expected = add(wedge(*currents), {(): mm(rows, cinv, transpose(rows))[0][1]},
                           scale(-1, bilinear), {(): 7})
            self.assertEqual(ordered, expected)
            self.assertEqual(left(0, left(1, exponential)), ordered)
        for n in range(8):
            self.assertEqual(sign(tuple(reversed(range(n)))), (-1)**(n*(n-1)//2))

    def test_paired_complete_outputs(self):
        # Paired real blocks [[x,y],[-y,x]] commute with the pair structure.
        # The minor need not be normalized. Include a vanishing vacuum minor.
        def block(i, j, trial):
            x, y = (i+1)*(j+2)+trial, (i-j)**2-2*j+trial
            if trial == 0 and i < 2:
                x = y = 0
            return ((x, y), (-y, x))

        for m, trial in product((1, 2, 3), range(3)):
            rows = [tuple(z for j in range(m) for z in block(i, j, trial)[k])
                    for i in range(4) for k in range(2)]
            reference = frozenset((0, 1))
            minors = {w: det([rows[i] for i in w])
                      for w in combinations(range(8), 2*m)}
            pair_minor = {}
            for a in sets(range(4)):
                occ = reference.symmetric_difference(a)
                w = tuple(i for i in range(8) if i//2 in occ)
                pair_minor[frozenset(a)] = minors.get(w, 0)
            self.assertGreaterEqual(min(pair_minor.values()), 0)
            if trial == 0:
                self.assertEqual(pair_minor[frozenset()], 0)
                if m <= 2:
                    self.assertGreater(max(pair_minor.values()), 0)
            for output in sets(range(4)):
                other = [i for i in range(4) if i not in output]
                for active in sets(other):
                    # Sum the absolute squares before assigning pairs.
                    lhs = 0
                    for w, d in minors.items():
                        count = [sum(j//2 == i for j in w) for i in range(4)]
                        if all(count[i] == (1 if i in active else 2*int(i in reference))
                               for i in other):
                            lhs += d*d

                    def retained(a):
                        return sum(pair_minor[frozenset(a).union(e)] for e in sets(output))

                    rhs = sum(retained(a)*retained(set(active)-set(a)) for a in sets(active))
                    self.assertEqual(lhs, rhs)
        for chirality in (-1, 1):
            self.assertEqual(2*chirality % 4, 2)
            for other in (-1, 1):
                self.assertEqual((2*chirality+2*other) % 4, 0)

    def test_transport_units_and_scalar_power(self):
        # L exponents after the per-anchor sum and unit conversion.
        columns = {(1, 0): -F(7, 2), (2, 0): -3, (1, 1): -F(9, 2), (2, 2): -5}
        for (q, p), power in columns.items():
            self.assertEqual(power+4+p-F(q, 2), 0)
        for p in range(3):
            self.assertEqual((-3, -4, -5)[p]+p, -3)
        self.assertGreater(-4+4+1-F(1, 2), 0)  # dropping the parity gain
        self.assertEqual(4-4*F(1, 2), 2)  # a four-row scalar may diverge
        for p in range(1, 7):
            before = -4 if p == 1 else -5
            change = -F(1, 20) if p == 1 else F(3, 4)
            self.assertLessEqual(before+4+F(1, 20)+change, 0)
        # M=m H with m,H>=1. Compare the exponents of m and H independently.
        def exponents(p):
            if p == 0:
                return (0, 0)
            return (-F(9, 20), -F(2, 5)) if p == 1 else (0, -F(3, 4))

        for length in range(2, 6):
            for parts in product(range(4), repeat=length):
                for j in range(2):
                    self.assertLessEqual(sum(exponents(p)[j] for p in parts),
                                         exponents(sum(parts))[j])
        self.assertEqual(-F(2, 5)+F(1, 15), -F(1, 3))
        ordinary, equation, clover, auxiliary = F(5, 2), F(3, 2), F(1, 2), F(5, 2)
        self.assertEqual((ordinary, ordinary+clover, ordinary+auxiliary,
                          equation+auxiliary, equation+clover), (F(5, 2), 3, 5, 4, 2))


    def test_paths_on_the_lift(self):
        # Generate paths in two ternary levels with varying lower corners.
        # Each digit appends increasing coordinate runs in the same cube.
        def runs(z, width):
            o = [x-x % width for x in z]
            yield tuple(o)
            while width > 1:
                width //= 3
                for i in range(2):
                    for _ in range((z[i]//width) % 3 * width):
                        o[i] += 1
                        yield tuple(o)
            self.assertEqual(tuple(o), z)

        def dist(z, w):
            return max(abs(x-y) for x, y in zip(z, w, strict=True))

        paths = [(z, list(runs(z, b))) for z in product(range(9), repeat=2)
                 for b in (3, 9)]
        edges = {(i, j) for i, (x, _) in enumerate(paths)
                 for j, (_, path) in enumerate(paths) if i != j and
                 any(dist(x, v) <= 1 for v in path)}
        for i, j in edges:
            x, y = paths[i][0], paths[j][0]
            self.assertTrue(all(x[l] <= y[l]+1 for l in (0, 1)))
            if (j, i) in edges:
                self.assertLessEqual(dist(x, y), 1)
        # Using periodic distance in the arrow hypothesis loses this implication.
        self.assertEqual(min(abs(8-0), 9-abs(8-0)), 1)
        self.assertGreater(8, 0+1)
        for n in (3, 9, 27):
            end = [(j % n, 0) for j in range(n+1)]
            self.assertEqual(end[0], end[-1])
            self.assertEqual(len(set(end)), n)
            self.assertEqual(len(set(zip(end, end[1:]))), n)

    def test_power_of_each_record_system(self):
        # -1 records a terminal cause. Collapse the two such alternatives.
        count = 0
        for n in range(1, 6):
            choices = [[j for j in range(-1, n) if j != i] for i in range(n)]
            for record in product(*choices):
                count += 1
                lengths = [len(c) for c in cycle_lengths(record)]
                deleted = n-sum(lengths)
                # Worst choice for the positions of distinguished paths:
                # every deletion and one endpoint in each remaining cycle.
                cost = F(17, 20)*deleted + sum(F(23*l-43, 10) for l in lengths)
                self.assertGreaterEqual(cost, max(F(3, 10), F(3*n, 20)))
                pure = cost+F(deleted+len(lengths), 2)
                self.assertGreaterEqual(pure, F(2*n, 5))
                for gamma in (F(1, 100), F(1, 5000)):
                    raw = (F(3, 2)-3*gamma)*deleted
                    raw += sum(F(5*l, 2)-4-4*gamma*(l-1) for l in lengths)
                    for pairs in range(4):
                        k = n+2*pairs
                        self.assertGreaterEqual(raw+pairs, F(k, 2)+(k % 2)-4*n*gamma)
        self.assertEqual(count, sum(n**n for n in range(1, 6)))
        self.assertEqual(2+F(5, 2)-4-F(4, 20), F(3, 10))
        self.assertEqual(F(3, 10)-2*F(1, 40), F(1, 4))
        self.assertLess(2+2-4-F(4, 20), 0)  # collision of distinguished paths
        self.assertEqual(2+F(5, 2)-4-1-F(3, 20), -F(13, 20))

    def test_inverse_source_and_exchange_degrees(self):
        # Exact minimum power for each formal product. Store twice the exponent.
        cap = 16
        even = range(0, cap+1, 2)
        odd = range(1, cap+1, 2)
        for noisy in (False, True):
            inverse0 = 0 if noisy else -2
            h_inv = {0: inverse0}
            source = {1: inverse0}
            for k in even[1:]:
                h_inv[k] = min(inverse0+j+2+h_inv[k-j] for j in even[1:] if j <= k)
                self.assertEqual(h_inv[k], k+(2 if noisy else -2))
            for k in odd[1:]:
                source[k] = min(inverse0+j+1+sum(source[i] for i in parts)
                                for j in odd[1:] for parts in compositions(k, j, odd))
                self.assertEqual(source[k], (k+1)*(1 if noisy else -1))
            for invariant in (False, True):
                pre = {}
                start = 2 if invariant else 0
                for j in even:
                    powers = [l+3+h_inv[m]+r+3 for l, m, r in compositions(j, 3, even)
                              if l >= start and r >= start]
                    if powers:
                        pre[j] = min(powers)
                self.assertEqual(min(pre), 2*start)
                for k in even[start:]:
                    best = min(v+sum(source[i] for i in parts) for j, v in pre.items()
                               for parts in compositions(k, j, odd))
                    self.assertEqual(best, k+6 if noisy else 4-k)
        for b in (1, 3, 9, 27, 81, 3**100):
            noise = F(b-1, 2*b)
            herm = F(1, b)+noise
            self.assertEqual(1/herm, F(2*b, b+1))
            self.assertLess(6/herm**5, 192)
            self.assertEqual(1/(herm-noise), b)
        self.assertEqual(len(tuple(combinations(range(4), 2))), 6)

    def test_legendre_shift_and_exchange_sign(self):
        # W = eta^T C^-1 eta/4 + tau^T U eta + d tau_1 tau_2.
        # Direct substitution at a fixed classical field, including odd shifts.
        c = ((0, 1), (-1, 0))
        h = ((0, -F(1, 2)), (F(1, 2), 0))
        h_inv = ((0, 2), (-2, 0))
        self.assertEqual(mm(h, h_inv), eye(2))
        phi, tau, eta = (gen(0), gen(1)), (gen(2), gen(3)), (gen(4), gen(5))
        for u in (eye(2), ((1, -3), (-2, 1)), ((0, 3), (0, 5))):
            g = add(half(eta, h), pair(tau, u, eta), scale(7, wedge(*tau)))
            stationary = matvec(h_inv, plus(phi, matvec(transpose(u), tau)))
            subs = {i+4: p for i, p in enumerate(stationary)}
            for i in range(2):
                self.assertEqual(replace(left(i+4, g), subs), phi[i])
            k = replace(add(g, scale(-1, pair(eta, eye(2), phi))), subs)
            self.assertEqual(replace(k, {2: {}, 3: {}}), pair(phi, c, phi))
            exchange = mm(u, h_inv, transpose(u))[0][1]
            self.assertEqual(left(3, left(2, k)), {(): 7+exchange})
            if det(u):
                self.assertNotEqual(7+exchange, 7-exchange)


if __name__ == "__main__":
    unittest.main(verbosity=2)
