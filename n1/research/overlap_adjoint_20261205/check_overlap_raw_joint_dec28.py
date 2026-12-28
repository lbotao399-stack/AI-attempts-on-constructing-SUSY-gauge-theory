"""Rational finite checks of the mixed raw coefficients and cut powers.

No estimates on the measure or limits are tested here.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import permutations, product
from pathlib import Path
import re
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    COUNTS[name] += 1


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    for name, count, commit, digest, review in (
        ("passive", 21, "876962a992a493bbcd85b54455ecddf525a6f7b2",
         "dff17bdc695243fb2898c4da4150c2092bb71a94", "52d3c4d58ea21c9ade4448d4016710503dc163f5"),
        ("joint", 18, "0cb4938606b4bacb44ac31fbee889bca58478710",
         "008b5072b576bb83869e7adc459b22a6ca5dbb62", "df1c413f1ad603ab03f9ac8df7a12410f9e53184"),
    ):
        p = HERE / f"overlap_raw_{name}_dec28.md"
        r = HERE / f"raw_{name}_review_dec28.md"
        check("proof", digest == blob(p))
        check("review", review == blob(r) and digest in r.read_text() and commit in r.read_text())
        for doc in p, r:
            for link in re.findall(r"\]\(([\w./-]+\.md)(?:#[^)]*)?\)", doc.read_text()):
                check("link", (HERE / link).is_file())
        pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", p.read_text())
        check("coverage", len(pins) == len(set(pins)) == count)
        for link, h in pins:
            check("input", blob(HERE / link) == h)


def gaussian():
    # Direct Berezin integral against the ordered extraction by species.
    # Use an independent physical polarization in each of four slots.
    path = HERE / "check_overlap_bilinear_measured_contact_dec27.py"
    check("donor", blob(path) == "24677c297b586731da133f7ea1e1eef5cac3fdef")
    alg = runpy.run_path(str(path))
    mat, tr, col, sub, quad, integral, d, mul, add, exp, scale = (
        alg[k] for k in ("mul", "transpose", "combine", "substitute", "quadratic",
                         "integrate", "derivative", "times", "plus", "exponential", "scaled"))
    rng = Random(3051228)
    one = alg["IDENTITY"][4]
    gen = [{1 << i: Q(1)} for i in range(14)]
    x, theta, xi, eta, raw, centered = gen[:4], gen[4:8], gen[8:10], gen[10:11], gen[11:13], gen[13:]
    ranks = set()
    observed = Counter()

    def vec(*args):
        out = [{} for _ in range(4)]
        for a in args:
            out = [add(i, j) for i, j in zip(out, a)]
        return out

    def total(*args):
        w = {}
        for a in args:
            w = add(w, a)
        return w

    for trial in range(6):
        s = alg["skew"](rng, 4, trial % 3)
        ranks.add(alg["rank"](s))
        ci = [[0, 2, 0, 0], [-2, 0, 0, 0], [0, 0, 0, -3], [0, 0, 3, 0]]
        f = alg["random_matrix"](rng, 2, 4)
        fd = mat(f, mat(ci, s))
        eq = col(tr(f), xi)
        r = col(alg["random_matrix"](rng, 4, 1), eta)
        B = alg["random_matrix"](rng, 2, 4)
        u, v = col(tr(B), raw), col(tr(B[trial % 2:trial % 2+1]), centered)
        z = vec(u, v)
        # The centered species is the same retained row as one raw species.
        mixed = quad(v, ci, u)
        half = quad(u, ci, u, True)
        cross = quad(theta, ci, u)
        augmented = quad(vec(theta, z), ci, vec(theta, z), True)
        removed = quad(vec(theta, v), ci, vec(theta, v), True)
        check("two species", add(augmented, removed, -1) == total(cross, mixed, half))
        check("mixed half required", bool(mixed) and mixed != half)
        density = quad(x, s, x, True)
        direct = integral(exp(total(density, quad(xi, fd, x), quad(vec(theta, r, z), one, x))), 4)
        direct = mul(exp(scale(-1, removed)), direct)
        # Reconstruct the independent centered characteristic polynomial.
        phi = integral(exp(add(density, quad(theta, one, x))), 4)
        phi = mul(exp(scale(-1, quad(theta, ci, theta, True))), phi)
        phi = {m >> 4: t for m, t in phi.items()}
        outside = total(quad(col(tr(fd), xi), ci, eq, True), quad(eq, ci, vec(r, z)),
                        quad(r, ci, r, True), quad(r, ci, z))
        ordinary = col(ci, vec(eq, r))
        external = col(ci, u)
        # Leave the equation self form in both computations. Applying its
        # inverse to both sides preserves equality on complementary lists.
        image = vec(theta, r, z)
        common = mul(exp(total(outside, quad(theta, one, ordinary))), sub(phi, 4, image))
        check("full singular polynomial", direct == mul(exp(total(cross, mixed, half)), common))
        check("no raw hits at degree zero",
              {m: t for m, t in direct.items() if not (m & (3 << 11))}
              == {m: t for m, t in common.items() if not (m & (3 << 11))})

        def extract(polynomial, word):
            for i in reversed(word):
                polynomial = d(polynomial, i + 4)
            return {m: t for m, t in polynomial.items() if not (m & (15 << 4))}

        for length in range(1, 5):
            for word in permutations(range(4), length):
                # Assign every derivative to the centered letter, to a
                # measured shift or to the raw shift. Bring all shifts
                # to the left in the original exterior order.
                sectors = {}
                for assignment in product(range(3), repeat=length):
                    factor = {0: Q(1)}
                    letters = []
                    for i, a in zip(word, assignment):
                        if a:
                            b = (ordinary if a == 1 else external)[i]
                            factor = mul(factor, scale((-1)**len(letters), b))
                        else:
                            letters.append(i)
                    key = (assignment.count(1), assignment.count(2))
                    c = mul(factor, extract(sub(phi, 4, image), letters))
                    sectors[key] = add(sectors.get(key, {}), c)
                center = total(*(w for (_, k), w in sectors.items() if not k))
                check("ordered elementary shifts", mul(exp(outside), center) == extract(common, word))
                check("ordered raw shifts", mul(exp(total(outside, mixed, half)), total(*sectors.values()))
                      == extract(direct, word))
                if length == 3:
                    # At one raw slot the only terms left after deleting
                    # half forms and simultaneous hits are the three
                    # passive placements, with alternating signs.
                    s0 = {}
                    for j, i in enumerate(word):
                        rem = word[:j] + word[j+1:]
                        s0 = add(s0, mul(external[i], extract(sub(phi, 4, image), rem)), (-1)**j)
                    check("single cubic signs", s0 == sectors[0, 1])
                    observed["single"] += bool(s0)
                    observed["mixed"] += bool(sectors[1, 1])
        observed["centered raw"] += bool(mul(mixed, common))
    check("all ranks", ranks == {0, 2, 4})
    check("nonzero challenges", all(observed[k] for k in ("single", "mixed", "centered raw")))


def subsets():
    # Two Ward occurrences and a bilinear. A missing physical label,
    # a numerical removal, and a passive replacement all preclude
    # selecting that row for another shift. Slot words use 0 for a
    # centered letter, 1 for a measured shift, 2 for an auxiliary shift.
    # Keep repeated measurements distinct until the final coefficient.
    words = [("absent", "number", "passive", *product(range(3), repeat=n))
             for n in (3, 3, 2)]
    for parts in product(*words):
        labels = tuple(i for i, word in enumerate(parts) if word != "absent")
        raw = tuple(i for i, word in enumerate(parts) if isinstance(word, tuple) and 2 in word)
        expected = int(all(i < 2 and sum(parts[i]) == 2 for i in raw))
        # Count each complementary coefficient in the proposed subset sum.
        count = 0
        for size in range(4):
            selected = {i for i in range(2) if (size >> i) & 1}
            if not selected.issubset(labels):
                continue
            if any(parts[i] not in ((2, 0, 0), (0, 2, 0), (0, 0, 2)) for i in selected):
                continue
            if any(i not in selected for i in raw):
                continue
            count += 1
        check("mandatory complementary placements", count == expected)


def powers():
    # Store exponents of M in half units, and represent m_s by a
    # subinterval of the full logarithmic length. No Fourier estimates.
    for steps in range(1, 25):
        for cut in range(steps+1):
            for n in range(10):
                for j in range(n+1):
                    site = (1-3*n-2*j)*steps
                    ward = site + (n-1)*(steps-cut)
                    clover = ward-2*steps
                    pair = (-2-3*n-2*j)*steps+n*(steps-cut)
                    loc = -2*(n+j)*steps-n*cut
                    check("Ward cut", ward == cut+loc)
                    check("closed clover", clover-5*cut == -2*steps-4*cut+loc)
                    check("open bilinear", pair-5*cut == -2*steps-5*cut+loc)
                    check("Ward after cut", ward-5*cut <= -2*(n+j)*steps)
                    # A pure raw block has one continuing exterior slot.
                    # An isolated external color at a fixed frame is
                    # allowed only in the comparison at tiny radii.
                    for k in range(n+1):
                        ordinary_rate = (0 if n == k else (1 if (n-k) % 2 else 2))
                        ward_rate = (-1 if k % 2 == 0 else 0)
                        pair_rate = (-1 if k % 2 == 1 else 0)
                        check("Ward joining", ward_rate+ordinary_rate <= n-1)
                        check("pair joining", pair_rate+ordinary_rate <= n)
    for degree in (2, 3):
        for hits in (2, 3):
            if hits > degree:
                continue
            for labels in product((0, 1, 2), repeat=hits):
                raw = labels.count(2)
                ordinary = labels.count(1)
                power = 4 + (Q(1, 2) if degree == 3 else -1) - Q(3*hits, 2) - raw - ordinary
                check("root count", power == Q(3*(degree-hits), 2) - raw - ordinary)
                for cycles in range(8):
                    odd = degree-hits == 1 and cycles <= 2
                    paid = Q(3*cycles, 4) + Q(3*int(odd), 2)
                    check("unspent raw saving", power-paid <= -raw-ordinary)
                for length in range(3, 13):
                    check("longer cycle", power-Q(9*length-15, 4) <= -raw-ordinary)
                check("output on cycle", power-Q(3, 4)-Q(3, 2) <= -raw-ordinary)
    check("one incident site", 4-2*Q(5, 2) == -1)


if __name__ == "__main__":
    for test in (sources, gaussian, subsets, powers):
        test()
    for k, v in sorted(COUNTS.items()):
        print(k, v)
    print("PASS", sum(COUNTS.values()), "finite checks")
