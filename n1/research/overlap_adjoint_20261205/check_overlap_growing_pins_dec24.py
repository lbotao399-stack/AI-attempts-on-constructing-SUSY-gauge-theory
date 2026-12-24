"""Rational finite checks for growing pins. Run with python3 -I -B -W error."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import factorial
from random import Random


counts = Counter()
rng = Random(20261224)


def check(label, claim):
    if not claim:
        raise AssertionError(label)
    counts[label] += 1


def subsets(indices, even=False):
    for k in range(0, len(indices) + 1, 2 if even else 1):
        yield from combinations(indices, k)


def sign(order):
    return (-1)**sum(i > j for i, j in combinations(order, 2))


def mat(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def add(a, *others):
    for b in others:
        a = mat(len(a), len(a[0]), lambda i, j: a[i][j]+b[i][j])
    return a


def mul(a, *others):
    for b in others:
        bt = tr(b)
        a = [[sum(x*y for x, y in zip(u, v)) for v in bt] for u in a]
    return a


def block(a, f, b):
    return [x+y for x, y in zip(a, f)] + [x+y for x, y in zip(scale(-1, tr(f)), b)]


def select(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def identity(n):
    return mat(n, n, lambda i, j: int(i == j))


def inverse(a):
    n = len(a)
    w = [[Q(x) for x in row+unit] for row, unit in zip(a, identity(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if w[j][i])
        w[i], w[j] = w[j], w[i]
        w[i] = [x/w[i][i] for x in w[i]]
        for j in range(n):
            if j != i:
                w[j] = [x-w[j][i]*y for x, y in zip(w[j], w[i])]
    return [row[n:] for row in w]


def pfaffians(a):
    @cache
    def pf(slots):
        if not slots:
            return Q(1)
        i, rest = slots[0], slots[1:]
        return sum((-1)**r*a[i][j]*pf(rest[:r]+rest[r+1:])
                   for r, j in enumerate(rest) if a[i][j])
    return pf


def random_skew(n):
    r = mat(n, n, lambda i, j: rng.randrange(-4, 5))
    return add(r, scale(-1, tr(r)))


def charge(n, pairs):
    a = mat(n, n, lambda i, j: 0)
    for i, j, s in pairs:
        a[i][j], a[j][i] = s, -s
    return a


def families(ends, pairs):
    """All disjoint nontrivial paths, skipping ends destined for the direct minor."""
    yield ()
    for i, start in enumerate(ends):
        for j in range(i+1, len(ends)):
            for k in range(1, len(pairs)+1):
                for used in permutations(pairs, k):
                    available = tuple(p for p in pairs if p not in used)
                    remaining = ends[i+1:j]+ends[j+1:]
                    for flips in product((0, 1), repeat=k):
                        path = [start]
                        for p, flip in zip(used, flips):
                            path.extend(p[flip::1-2*flip])
                        path.append(ends[j])
                        for rest in families(remaining, available):
                            yield (tuple(path),)+rest


def algebra():
    # Three real spin pairs in nonconsecutive slot order. Include partial
    # lift sets, both charge signs, random skew mixing and exact kernels.
    n, r = 6, 6
    ps = ((0, 3, -1), (1, 4, 1), (2, 5, -1))
    fine = tuple(range(n))
    ext = tuple(range(r))
    f = mat(r, n, lambda i, j: rng.randrange(-2, 3))
    f[:3] = identity(n)[:3]
    contact = random_skew(r)
    failures = Counter()
    for length, b, missing in product((1, 2, 3), (1, 9), (0, 1, 2)):
        lifted = ps[:length]
        aux = tuple(sorted(i for p in lifted for i in p[:2]))
        pins = charge(n, lifted)
        c = select(pins, aux, aux)
        restrict = select(identity(n), aux, fine)
        q = scale(Q(1, b), restrict)
        delta = mul(tr(q), c, q)
        vanish = min(length, missing)
        a = charge(n, ps[vanish:])
        # Mix columns while preserving rank and keeping the pinned kernel
        # transverse. Leave the maximally singular fixture unmodified.
        if vanish < length or not missing:
            rot = mat(n, n, lambda i, j: int(i == j) +
                      (rng.randrange(-2, 3) if j > i else 0))
            a = mul(tr(rot), a, rot)
        ap = add(a, delta)
        g = inverse(ap)
        check("inverse", mul(g, ap) == identity(n))
        h = add(g, mul(g, delta, g))
        transformed = mul(delta, g)
        direct = pfaffians(block(contact, f, a))
        def translated(s):
            return pfaffians(block(add(contact, mul(f, add(g, scale(s, mul(g, delta, g))),
                                                    tr(f))), mul(f, tr(transformed)), a))
        good, wrong = translated(1), translated(-1)
        check("skew", tr(h) == scale(-1, h))
        k = add(contact, mul(f, g, tr(f)))
        v = mul(f, g, tr(q), c)
        w = add(c, scale(-1, mul(c, q, g, tr(q), c)))
        joint = block(k, v, w)
        pf_joint = pfaffians(joint)
        pf_k = pfaffians(k)
        pf_a = pfaffians(a)(fine)
        pf_ap = pfaffians(ap)(fine)
        pf_c = pfaffians(c)
        pf_w = pfaffians(w)
        all_aux = tuple(range(len(aux)))
        full_sign = pf_c(all_aux)
        paired = tuple(tuple(r+aux.index(i) for i in p[:2]) for p in lifted)
        padded_aux = tuple(r+i for i in all_aux)
        prefactors = {}
        for used in subsets(lifted):
            u = {i for p in used for i in p[:2]}
            rest = tuple(i for i, x in enumerate(aux) if x not in u)
            target = add(a, scale(Q(1, b*b), charge(n, used)))
            pf_target = pfaffians(target)(fine)
            check("pair deletion", pf_ap*pf_w(rest) == pf_target*pf_c(rest))
            prefactors[tuple(r+i for i in rest)] = pf_target*pf_c(rest)/full_sign
        for j in subsets(ext, even=True):
            slots = j+tuple(r+i for i in fine)
            exact = direct(slots)
            check("translation", exact == good(slots))
            failures["translation"] += exact != wrong(slots)
            check("auxiliary", exact*full_sign == pf_ap*pf_joint(j+padded_aux))
            total = plain = reversed_end = Q(0)
            for paths in families(j, paired):
                order = tuple(i for path in paths for i in path)
                unpaired = tuple(i for i in j if i not in order)
                tail = tuple(i for i in padded_aux if i not in order)
                x = prefactors[tail]*pf_k(unpaired)
                for path in paths:
                    for i, t in zip(path[::2], path[1::2]):
                        x *= joint[i][t]
                parity = sign(order+unpaired+tail)
                plain += x
                total += parity*x
                reversed_end += parity*x*(-1)**len(paths)
                counts["path families"] += 1
            check("alternating paths", exact == total)
            failures["permutation"] += exact != plain
            failures["terminal"] += exact != reversed_end
            if not pf_a and exact:
                counts["surviving singular coefficients"] += 1
    check("singular samples", counts["surviving singular coefficients"] > 0)
    for err in ("translation", "permutation", "terminal"):
        check("negative controls", failures[err] > 0)

    # Full spin/color order at a single physical site.
    donor = tuple((i, i+3, -1) for i in range(3)) + tuple(
        (i, i+3, 1) for i in range(6, 9))
    check("orientation", pfaffians(charge(12, donor))(tuple(range(12))) == -1)

def principal_minors():
    # For a real positive matrix on sites use the charge on two spin
    # coordinates in separated order. Pin all subsets at both endpoints.
    n = 4
    site = tuple(range(n))
    all_slots = tuple(range(2*n))
    all_rows = identity(2*n)
    orient = (-1)**(n*(n-1)//2)

    def form(t):
        zero = mat(n, n, lambda i, j: 0)
        return block(zero, t, zero)

    for rank in (0, 1, 2, 3, 4):
        r = mat(n, n, lambda i, j: rng.randrange(-3, 4) if i < rank else 0)
        t = mul(tr(r), r)
        pfs = {}
        for subset in subsets(site):
            pinned = add(t, mat(n, n, lambda i, j: int(i == j and i in subset)))
            a = form(pinned)
            body = pfaffians(a)(all_slots)*orient
            pfs[subset] = body
            check("pin positivity", body >= 0)
            test_matrix = pfaffians(block(scale(0, a), all_rows, a))
            for j in subsets(all_slots, even=True):
                y = tuple(sorted({i % n for i in j} | set(subset)))
                if y != subset:
                    plus = add(t, mat(n, n, lambda i, j: int(i == j and i in y)))
                    bound = pfaffians(form(plus))(all_slots)*orient
                else:
                    bound = body
                check("residual compression", abs(test_matrix(j+tuple(
                    i+2*n for i in all_slots))) <= 2**len(y)*bound)
        for j in subsets(site):
            check("pair coefficients", sum((-1)**(len(j)-len(s))*pfs[s]
                                           for s in subsets(j)) >= 0)
        endpoint = random_skew(2*n)
        initial = form(t)
        diff = add(endpoint, scale(-1, initial))
        p, e = pfaffians(initial), pfaffians(diff)
        value = Q(0)
        for j in subsets(all_slots, even=True):
            rest = tuple(i for i in all_slots if i not in j)
            value += sign(j+rest)*p(rest)*e(j)
        check("endpoint exterior expansion", value == pfaffians(endpoint)(all_slots))


def thermal_blocks():
    # Check the interpolation for exact real coisometries and a skew
    # kinetic term. This example uses four sites folded into two then one.
    q = [[Q(3, 5), Q(4, 5), 0, 0], [0, 0, Q(4, 5), -Q(3, 5)]]
    u = [[Q(-5, 13), Q(12, 13)]]
    coarse = mul(u, q)
    p = mul(tr(q), q)
    r = mul(tr(coarse), coarse)
    check("nested means", mul(p, r) == mul(r, p) == r)
    check("nested means", mul(q, tr(q)) == identity(2))
    zero = scale(0, p)
    n = len(p)
    fine = tuple(range(2*n))
    for h in (3, 9, 27, 81):
        b = 3*h
        th, tb = Q(2, h-1), Q(2, b-1)
        delta = add(scale(th, p), scale(-tb, r))
        check("increment operator", b*th <= 9)
        for v in product(range(-1, 2), repeat=n):
            x = mul([v], delta, tr([v]))[0][0]
            check("increment form", 0 <= x <= th*sum(w*w for w in v))
        c0 = Q(h-1, 2*h)
        check("contact recurrence", Q(1, 3)+c0/3 == Q(b-1, 2*b))
        for mass, strength in product((0, Q(1, 125), 1), (0, Q(1, 2), 1)):
            # Cayley circle, with antiperiodic free sample replaced by
            # an invertible four-coordinate symbolic block.
            skew = random_skew(n)
            d = inverse(add(identity(n), skew))
            check("circle", mul(tr(d), d) == scale(Q(1, 2), add(d, tr(d))))
            dm = add(scale(1-mass, d), scale(mass, identity(n)))
            l = add(dm, scale(tb, r), scale(strength, delta))
            a = block(zero, l, zero)
            e = block(zero, delta, zero)
            l1 = mul(inverse(l), delta)
            p0 = pfaffians(a)(fine)
            pf = pfaffians(a)
            change = sum(sign((i, j)+tuple(k for k in fine if k not in (i, j)))*
                         e[i][j]*pf(tuple(k for k in fine if k not in (i, j)))
                         for i, j in combinations(fine, 2))
            check("trace derivative", change == p0*sum(l1[i][i] for i in range(n)))
            check("two-spin determinant", p0 == sum(
                sign(order)*product_entries(l, order) for order in permutations(range(n))))


def product_entries(l, order):
    result = Q(1)
    for i, j in enumerate(order):
        result *= l[i][j]
    return result


def distances():
    def dist(x, y, n):
        d = abs(x-y)
        return min(d, n-d)

    for b, n in product((3, 9, 27), (2, 4, 6, 8)):
        for i, j in product(range(n*b), repeat=2):
            r = dist(i//b, j//b, n)
            check("periodic block bounds", b*(r-1) <= dist(i, j, n*b) <= b*(r+1))
        for locus in ((0,), (0, n*b-1), (0, n*b//2, n*b-1)):
            for i in range(n*b):
                check("cutoff Lipschitz", abs(
                    min([b]+[dist(i, x, n*b) for x in locus]) -
                    min([b]+[dist((i+1) % (n*b), x, n*b) for x in locus])) <= 1)
    for size in (2, 4, 6, 8, 10):
        for _ in range(8):
            b, n = 9, 10
            sites = [tuple(rng.randrange(n*b) for _ in range(4)) for _ in range(size)]
            h = random_skew(size)
            def d(i, j, step):
                return sum(dist(x//step, y//step, n*b//step)
                           for x, y in zip(sites[i], sites[j]))
            def pairings(seq):
                if not seq:
                    yield 0, 0, Q(1)
                    return
                u, rest = seq[0], seq[1:]
                for k, v in enumerate(rest):
                    for fine, coarse, weight in pairings(rest[:k]+rest[k+1:]):
                        yield (fine+d(u, v, 1), coarse+d(u, v, b),
                               weight*(-1)**k*h[u][v])
            full = tuple(range(size))
            terms = list(pairings(full))
            least = min(a for a, _, _ in terms)
            for length, degree, _ in terms:
                check("matching powers", b*(degree+2*size) >= length >= least)
            for z in (Q(-1, 2), 0, 1, Q(7, 6)):
                a = mat(size, size, lambda i, j: h[i][j]*z**d(i, j, b))
                check("weighted Pfaffian", pfaffians(a)(full) == sum(
                    x*z**r for _, r, x in terms))


def prices():
    # Exact powers and rational implications used in the analytic bounds.
    check("heat constant", 14+28*(1+Q(30, 4096)) < 45)
    check("weighted inverse", Q(2824, 2**22) < Q(1, 56))
    check("scalar signs", Q(3, 2)+Q(16, 9) < 4)
    check("scalar signs", Q(1, 16)-Q(1, 32) == Q(1, 32))
    check("scalar signs", 1+Q(8, 9)**2 == Q(145, 81))
    for i in range(1, 513):
        eta = Q(i, 2052)
        kappa = eta/80
        check("resampling powers", 27*kappa/4 < Q(3, 4) < 1-(4+eta/2)/20)
        check("direct powers", 3*kappa/4-kappa < -kappa/5)
        check("weight powers", -19*kappa/100+kappa/80 < -kappa/6)
        check("pair powers", Q(3, 4)-kappa > 0)
    for n in range(1, 18):
        ways = [0]*(n+1)
        ways[0] = 1
        for r in range(2, n+1, 2):
            ways[r] = sum(factorial(r)//(factorial(k)*factorial(r-k))*ways[r-k]
                          for k in range(2, r+1, 2))
        check("ordered even partitions", ways[n] <= 2**(n-1)*factorial(n))


if __name__ == "__main__":
    algebra()
    principal_minors()
    thermal_blocks()
    distances()
    prices()
    assertions = sum(value for key, value in counts.items()
                     if key not in ("path families", "surviving singular coefficients"))
    print(dict(sorted(counts.items())))
    print(f"PASS: {assertions:,} exact assertions")
