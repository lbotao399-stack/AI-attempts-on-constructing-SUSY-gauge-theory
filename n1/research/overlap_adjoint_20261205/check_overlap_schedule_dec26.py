"""Exact finite controls for one increasing-order adjoint overlap schedule.

These are regression tests of finite identities, not uniform estimates or
a verification of the analytic hypotheses in the linked manuscripts.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, product
from math import ceil, comb, factorial, prod
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parent
PINS = {
    "overlap_schedule_bands_dec26.md": "74bd292239c35addb62e0774ca61a0914f78a452",
    "overlap_schedule_bands_review_dec26.md": "38843b34aea844c787f512ab0daaf54959790d13",
    "overlap_schedule_columns_dec26.md": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_columns_review_dec26.md": "aec79e47988760da75c64e5082b3861ddaee74e9",
    "overlap_schedule_common_dec26.md": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_common_review_dec26.md": "d3acd620bcfb758aabe0505d9ba13bca3523710a",
    "overlap_schedule_derivatives_dec26.md": "fbdcb76d2c635202ced943ba9b9ca62f88abf29e",
    "overlap_schedule_derivatives_review_dec26.md": "09ad02a1ecda5223782126925b4718508e559f82",
    "overlap_schedule_limits_dec26.md": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_limits_review_dec26.md": "8d02537d979bd44867e81949d2d6de9e8070d9db",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_products_review_dec26.md": "efcf669b73383bb72175afc7c4db78b941e03d9d",
    "overlap_schedule_ratio_dec26.md": "da2614105c391e79be4e5a213805338f0ff91923",
    "overlap_schedule_ratio_review_dec26.md": "83fa3ff67b35c77a4a92dcaca7a15f24acf44f3a",
    "overlap_schedule_reflection_dec26.md": "beb174559c379ad9e4ffc9b8e89671e49aeee1ba",
    "overlap_schedule_reflection_review_dec26.md": "429fa72d448d000f12a3c4100df755a7adb51ef3",
    "overlap_schedule_stationary_dec26.md": "2aed01970a66f66d323d33ed362d1e66aabe5280",
    "overlap_schedule_stationary_review_dec26.md": "e191f18440c09978a8f00c5f4e2da518759dcc17",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_schedule_step_review_dec26.md": "df952f956bd87f4d773bb685cf089581b7aec20c",
    "overlap_schedule_tangent_dec26.md": "ffd0ec4dda00d0dd630947703869f086a53e975a",
    "overlap_schedule_tangent_review_dec26.md": "fe7ceb3c1ba78fbb61307063c99a114eeaaa4f9c",
    "overlap_schedule_translations_dec26.md": "5f988c639db34254db83b538ce41e709b3d2a66e",
    "overlap_schedule_translations_review_dec26.md": "7ce76363badb40fae1275b38f7cb192c4c7a6899",
}


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def convolve(a, b, spacing=1):
    out = defaultdict(int)
    for x, cx in a.items():
        for y, cy in b.items():
            out[x + spacing * y] += cx * cy
    return dict(out)


def box(width, m):
    digit = {x: 1 for x in range(-(width // 2), width // 2 + 1)}
    a = {0: 1}
    for _ in range(m):
        a = convolve(a, digit)
    return a
def multiply(a, b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0, 1))
                 for i in (0, 1) for j in (0, 1))


def inverse(a):
    w, x, y, z = a
    return tuple(F(v, w*z-x*y) for v in (z, -x, -y, w))


def linear(a, b, c=1):
    return tuple(x+c*y for x, y in zip(a, b, strict=True))


def scale(c, a):
    return tuple(c*x for x in a)


ONE = (1, 0, 0, 1)
ZERO = (0, 0, 0, 0)


def chain(rows):
    m = ONE
    for a in rows:
        m = multiply(m, a)
    return m


def shuffle(left, right, odds):
    return (-1)**sum((right & odds & ((1 << j)-1)).bit_count()
                     for j in range(left.bit_length()) if (left & odds) >> j & 1)


def add(a, b, c=1):
    out = dict(a)
    for k, x in b.items():
        out[k] = out.get(k, 0) + c*x
        if not out[k]:
            del out[k]
    return out


def times(a, b, odds):
    out = defaultdict(F)
    for i, x in a.items():
        for j, y in b.items():
            if i & j == 0:
                out[i | j] += shuffle(i, j, odds)*x*y
    return {k: x for k, x in out.items() if x}


def series(a, odds, p, log=False):
    one = {0: F(1)}
    base = add(a, one, -1) if log else a
    assert base.get(0, 0) == 0
    term = one
    out = {} if log else one
    for j in range(1, p+1):
        term = times(term, base, odds)
        if not term:
            break
        c = F((-1)**(j-1), j) if log else F(1, factorial(j))
        out = add(out, term, c)
    return out


class Schedule(unittest.TestCase):
    def test_sources(self):
        self.assertEqual(len(PINS), 24)
        refs = 0
        for name, digest in PINS.items():
            path = ROOT / name
            self.assertEqual(blob(path), digest, name)
            data = path.read_text(encoding="utf-8")
            self.assertIn("693327be07b624cd7c98344da10f6c6bab533fbb", data)
            if "_review_" in name:
                self.assertIn(PINS[name.replace("_review_", "_")], data)
                self.assertRegex(data, r"/root/(?:heat_audit|folded_review)")
            pins = re.findall(r"^\* \[.*?\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*\.",
                              data, flags=re.M)
            self.assertEqual(len(pins), len(re.findall(r"^\* \[", data, re.M)))
            if "_review_" not in name:
                self.assertTrue(pins)
                refs += len(pins)
            for file, pin in pins:
                self.assertEqual(blob(ROOT / file), pin, (name, file))
        self.assertEqual(refs, 180)

    def test_variable_filter(self):
        for ratios in ((3,), (3, 3), (3, 9), (3, 3, 9), (3, 3, 3, 3)):
            for jumps in product((0, 1), repeat=len(ratios)-1):
                powers = [5+sum(jumps[:i]) for i in range(len(ratios))]
                direct = {0: 1}
                for i, L in enumerate(ratios):
                    direct = convolve(direct, box(L, powers[i]), prod(ratios[i+1:]))
                M = prod(ratios)
                factored = box(M, powers[0])
                for i, jump in enumerate(jumps, 1):
                    if jump:
                        factored = convolve(factored, box(prod(ratios[i:]), jump))
                self.assertEqual(direct, factored)
                self.assertEqual(sum(direct.values()),
                                 prod(L**m for L, m in zip(ratios, powers, strict=True)))
                self.assertLessEqual(sum(F(jump, prod(ratios[:i]))
                                         for i, jump in enumerate(jumps, 1)), F(1, 2))
                for j in range(powers[0]+1):
                    sums = [0]*M
                    for x, v in direct.items():
                        sums[x % M] += v*x**j
                    self.assertEqual(len(set(sums)) == 1, j < powers[0])
                L = ratios[0]
                self.assertEqual(sorted(a+L*b for a in range(L) for b in range(M//L)),
                                 list(range(M)))
                self.assertEqual(F(1, L)*F(1, M//L), F(1, M))

    def test_congruence_and_cutoffs(self):
        for base in (3, 9, 27):
            for initial in (1, 3, 5):
                for growth in ((1, 2, 3, 2), (3, 2, 1, 4)):
                    k = initial
                    b = 2*k+1
                    start = b
                    steps = []
                    for j, factor in enumerate(growth):
                        cutoff = b+(j+1)*k
                        step = k*factor
                        end = cutoff+2*step+j*k
                        self.assertEqual((end-b) % k, 0)
                        steps.extend([k]*((end-b)//k))
                        self.assertEqual(base**start*prod(base**e for e in steps), base**end)
                        self.assertEqual((end-cutoff) % k, 0)
                        self.assertEqual((end+5*step-b) % k, 0)
                        self.assertEqual((1+2*j)*base**(end-start) % 2, 1)
                        b, k = end, step

    def test_reset_and_tangent(self):
        for y, kappa, action, local in product(range(-3, 4), (1, 2, 7), range(-2, 3), range(-2, 3)):
            dq = -F(y, kappa)
            change = local-dq
            self.assertEqual(y+kappa*dq, 0)
            self.assertEqual(-(29-change)*action+(dq-local)*action, -29*action)
        self.assertEqual(F(11, 3)-F(2, 3), 3)
        # Exact affine fixed point with both signs of the derivative.
        for j in range(-20, 21):
            q = F(j, 8000)
            response = 1/(1-q)
            self.assertTrue(F(398, 399) <= response <= F(400, 399))
        beta = [F((40+i)**2+(-1)**i, 40+i) for i in range(26)]
        u = [F(i*i-3*i, i+4)-F((-2)**(i % 6), 3+i) for i in range(len(beta))]
        for s, t in combinations(range(len(beta)), 2):
            direct = sum((u[i+1]-u[i])/beta[i+1] for i in range(s, t))
            by_parts = (u[t]-u[s])/beta[t] + sum(
                (u[i]-u[s])*(1/beta[i]-1/beta[i+1]) for i in range(s+1, t))
            self.assertEqual(direct, by_parts)
            self.assertEqual(prod(beta[i+1]/beta[i] for i in range(s, t)), beta[t]/beta[s])
        for L, ratio in product((3, 9, 81), (F(1), F(9, 8), F(2))):
            reading = (F(29, 30), F(1, 60), F(1, 60), F(29, 30))
            raw = scale(F(1, L**3)/ratio**2, reading)
            self.assertEqual(scale(F(L**4, L)*ratio**2, raw), reading)
            self.assertEqual(reading[0]+reading[1], F(59, 60))
            self.assertEqual(reading[0]-reading[1], F(19, 20))

    def test_projected_excitation_and_pole(self):
        # One-dimensional graph with plus coordinate first and slope 1/q.
        for numerator, denominator in product((-7, -2, 1, 5), (3, 11, 37, 101)):
            q = F(numerator, denominator)
            t = 1/q
            p = scale(1/(1+t*t), (1, t, t, t*t))
            m = (1, 0, t, 0)
            self.assertEqual(multiply(p, p), p)
            self.assertEqual(multiply(m, m), m)
            self.assertEqual(multiply(p, m), m)
            self.assertEqual(multiply(m, p), p)
            reg = chain([p, m, linear(ONE, p, -1)])
            self.assertEqual(reg, linear(m, p, -1))
            self.assertNotEqual(reg, m)
            self.assertNotEqual(m[1], m[2])
            self.assertEqual(q*reg[2], 1/(1+q*q))
            self.assertEqual(p[2], q/(1+q*q))
            self.assertEqual(chain([p, linear(ONE, m, -1), linear(ONE, p, -1)]),
                             scale(-1, reg))

    def test_ordered_lifts_and_inhomogeneous_recursion(self):
        matrices = [(i+2, -i, 1, 3+i) for i in range(8)]
        ratios = [3, 3, 9, 9, 9, 81, 81, 81]
        other = [(i+4, 2, -1, i+1) for i in range(8)]
        for s, t in combinations(range(len(ratios)+1), 2):
            a = [scale(L**4, x) for L, x in zip(ratios[s:t], matrices[s:t], strict=True)]
            b = [scale(L**4, x) for L, x in zip(ratios[s:t], other[s:t], strict=True)]
            ia, ib = [inverse(x) for x in a], [inverse(x) for x in b]
            self.assertEqual(chain(ia[::-1]), inverse(chain(a)))
            if t-s > 1:
                self.assertNotEqual(chain(ia), inverse(chain(a)))
            dif = ZERO
            for j in range(t-s):
                dif = linear(dif, chain(ib[j:][::-1]+[linear(a[j], b[j], -1)]+ia[:j+1][::-1]))
            self.assertEqual(dif, linear(chain(ib[::-1]), chain(ia[::-1]), -1))
            # Split A=D z+Q with one nontrivial complementary entry, D=(1,2).
            values = [ZERO]
            residual = [None]*(t-s)+[ZERO]
            forcing = [(j**2, 1, j-2, 5*j) for j in range(s, t)]
            z = [(j-2, 1, -j, 2*j+1) for j in range(s, t)]
            for j in reversed(range(t-s)):
                residual[j] = linear(multiply(a[j], residual[j+1]), forcing[j])
            for x, v in zip(ia, z, strict=True):
                values.append(multiply(x, linear(values[-1], v, -1)))
            second = [linear(r, scale(2, u)) for r, u in zip(residual, values, strict=True)]
            for j, x in enumerate(a):
                self.assertEqual(values[j], linear(multiply(x, values[j+1]), z[j]))
                self.assertEqual(second[j], linear(multiply(x, second[j+1]),
                                                    linear(forcing[j], scale(2, z[j]))))
            self.assertEqual(values[0], ZERO)
            self.assertEqual(second[-1], scale(2, values[-1]))

    def test_diagonal_factorials(self):
        for alpha in product(range(5), repeat=3):
            for gamma in product(*(range(i+1) for i in alpha)):
                remainder = tuple(x-y for x, y in zip(alpha, gamma, strict=True))
                n = sum(remainder)
                ways = factorial(n)//prod(factorial(x) for x in remainder)
                self.assertEqual(ways, comb(n, remainder[0])*comb(n-remainder[0], remainder[1]))
                # Differentiate normalized profile monomials, then set all slots equal.
                for y in (-2, 0, 3):
                    lhs = prod(F(y**(a-g)*prod(range(a-g+1, a+1)), factorial(a))
                               for a, g in zip(alpha, gamma, strict=True))
                    self.assertEqual(lhs, F(ways*y**n, factorial(n)))

    def test_koszul_and_descendants(self):
        # At fixed multidegree the nonempty support is a finite simplex.
        # Contract by wedging its least direction, including degree zero.
        def boundary(face):
            return {face[:j]+face[j+1:]: (-1)**j for j in range(len(face))}

        def wedge(face, pivot):
            return {} if pivot in face else {(pivot,)+face: 1}

        for k in range(1, 5):
            for support in combinations(range(4), k):
                for n in range(k+1):
                    for face in combinations(support, n):
                        h = {}
                        for f, c in wedge(face, support[0]).items():
                            h = add(h, boundary(f), c)
                        d2 = {}
                        for f, c in boundary(face).items():
                            h = add(h, wedge(f, support[0]), c)
                            d2 = add(d2, boundary(f), c)
                        self.assertEqual(d2, {})
                        self.assertEqual(h, {face: 1})

        def forms(d):
            return comb(3+d, 3) if d >= 0 else 0

        for n in range(31):
            closed = 6*forms(n)-4*forms(n-1)+forms(n-2)
            self.assertEqual(closed, 4*forms(n+1)-forms(n+2))
        counts = {6: 6, 7: 24, 8: 85, 9: 196, 10: 460}
        free = {}
        for w, n in counts.items():
            free[w] = n-sum(forms((w-v)//2)*k for v, k in free.items() if (w-v) % 2 == 0)
        self.assertEqual(free, {6: 6, 7: 24, 8: 61, 9: 100, 10: 156})

    def test_references_scalar_and_schwartz_orders(self):
        for dims in product((6, 7, 8, 9, 12, 15), repeat=4):
            p = len(dims)
            maximum = F(max(dims), 2)
            D = max(5, 4+ceil(p*max(maximum-4, 0)))
            r = (D+5+ceil(maximum))*p+2
            self.assertEqual(p*(D+1+ceil(maximum))-r, -4*p-2)
            delta = F(1, 40*p)
            radius = max(maximum-4, 0)+4*delta
            starts = {0: 0}
            for mask in range(1, 1 << p):
                weights = [F(h, 2) for i, h in enumerate(dims) if mask >> i & 1]
                n = len(weights)
                w = 4+sum(h-4 for h in weights)
                top = max(n, 5, 4+ceil(sum(max(h-4, 0) for h in weights)))
                if n == 1:
                    top = ceil(weights[0])
                starts[mask] = max(6, top)
                self.assertLessEqual(w, D)
                self.assertLessEqual(w-4+(2*n-1)*delta, n*(radius-2*delta))
                for j in range(p):
                    self.assertLessEqual(starts[mask & ~(1 << j)], starts[mask])
                if w.denominator == 1 and n >= 2:
                    power = w+F(1, 20)
                    if w >= 0:
                        power += F(1, 20)-(w+1)
                    self.assertLessEqual(power, F(-9, 10))
                    self.assertLessEqual(power+F(1, 20), F(-17, 20))
        for p, groups in product((1, 2, 5, 13, 80), range(2, 21)):
            self.assertLessEqual(groups*p, 2*p*(groups-1))

    def test_changing_mass_norm(self):
        for c, factor, jump in product((1, 3, 17, 71), (1, 2, 13), (4, 8, 24)):
            ai = 2048*c
            aj = factor*ai
            cj = factor*c
            old = 3**32
            new = old**jump
            # Square the transport coefficient from the fixed-ratio mass norm.
            self.assertGreater(F(new, old**3), 1)
            self.assertLess(F(4*cj, aj), F(1, 256))
            main = F(16*aj, ai*old)
            remainder = F(8*cj*(aj+1), new)
            self.assertLess(main, F(1, 256))
            self.assertLess(remainder, F(1, 256))
            for h, W in product((F(1), F(3, 2), F(2)), (F(1, 2), F(2))):
                # W=W_s/W_{s+1}, mass input at norm two in each component.
                lam = new/h**2
                incoming = 2*W/(ai*old)
                correction = cj*(W/new+F(2, aj*new))
                out = aj*new*(incoming+correction)/lam
                self.assertLessEqual(out, main+remainder)
                self.assertLess(out, F(1, 64))
        for b, L in product(range(1, 97), (3, 9, 81)):
            self.assertGreaterEqual(L*8*b-b, 8*(2*b)+2)

    def test_source_signs(self):
        for k in range(130):
            self.assertEqual((k-k % 2) % 4, (2*comb(k, 2)) % 4)
        for n in range(1, 10):
            for odd in range(1 << n):
                for left in range(1 << n):
                    right = ((1 << n)-1) ^ left
                    a, b = (left & odd).bit_count(), (right & odd).bit_count()
                    self.assertEqual(shuffle(left, right, odd)*shuffle(right, left, odd),
                                     (-1)**(a*b))
                    self.assertEqual(((a+b) % 2+2*a*b) % 4, (a % 2+b % 2) % 4)
                    if a % 2 == 0:
                        self.assertEqual((a+2*comb(a, 2)) % 4, 0)
                        self.assertEqual(shuffle(left, right, odd), shuffle(right, left, odd))

    def test_connected_translation_average(self):
        # Two disjoint groups on slots 0..2 and 3..5. Ordinary fields
        # may connect the groups. No scalar contact may cross them.
        p = 6
        full = (1 << p)-1
        first = 7
        last = full ^ first
        different = False
        for odds in (0, 3, 5, 17, 27, 43, 54, 63):
            allowed = [i for i in range(1, full+1) if (i & odds).bit_count() % 2 == 0]
            physical = {m: F(m % 5-2, m+2) for m in allowed}
            ns = series(physical, odds, p)
            for count in (3, 5):
                contacts, values, logs = [], [], []

                def mean(items):
                    total = {}
                    for item in items:
                        total = add(total, item, F(1, count))
                    return total

                for s in range(count):
                    c = {m: F((s+1)**2*(m+1)+s, 3+m)
                         for m in allowed if not (m & first and m & last)}
                    contacts.append(c)
                    z = times(series(add({}, c, -1), odds, p), ns, odds)
                    values.append(z)
                    logs.append(series(z, odds, p, log=True))
                averaged = times(series(add({}, mean(contacts), -1), odds, p), ns, odds)
                self.assertEqual(averaged, series(mean(logs), odds, p))
                different |= averaged != mean(values)
                for c, z, k in zip(contacts, values, logs, strict=True):
                    correction = add(c, mean(contacts), -1)
                    self.assertEqual(correction, add(mean(logs), k, -1))
                    factor = series(correction, odds, p)
                    self.assertEqual(times(factor, z, odds), averaged)
                    parts = [series({m: x for m, x in correction.items() if m & group}, odds, p)
                             for group in (first, last)]
                    self.assertEqual(times(*parts, odds), factor)
                    for m in allowed:
                        if m & first and m & last:
                            self.assertEqual(mean(logs).get(m), k.get(m))
        self.assertTrue(different)

    def test_chessboard_and_margins(self):
        def runs(cycle):
            n = len(cycle)
            if len(set(cycle)) == 1:
                return n, 0
            best = (0, 0)
            for i in range(n):
                if cycle[i] == cycle[i-1]:
                    continue
                run = 1
                while cycle[(i+run) % n] == cycle[i]:
                    run += 1
                best = max(best, (run, i))
            return best

        for n in range(2, 11, 2):
            for cycle in product(range(3), repeat=n):
                run, i = runs(cycle)
                if run == n:
                    continue
                half = (cycle+cycle)[i:i+n//2]
                self.assertGreater(runs(half+half[::-1])[0], run)
            self.assertEqual(F(1, n)**4*n**4, 1)
            for face, cell in product(range(n), repeat=2):
                self.assertNotEqual((2*face-1-cell) % n, cell)
        # Enumerate quarter-mesh offsets for translated cubes on each axis.
        for p, width, delta in product(range(1, 7), (1, 5, 9), (1, 3, 4)):
            ell = 1+ceil(p*(F(width+2*delta, 4)+2))
            for shift in range(4*ell):
                bad = set()
                for j in range(p):
                    lo = shift*(2*j+1)+j*j-delta
                    hi = lo+width+2*delta
                    excluded = {y % ell for y in range(ceil(F(lo, 4)), hi//4+1)}
                    self.assertLessEqual(len(excluded), F(width+2*delta, 4)+2)
                    bad.update(excluded)
                self.assertLess(len(bad), ell)


if __name__ == "__main__":
    unittest.main(verbosity=2)
