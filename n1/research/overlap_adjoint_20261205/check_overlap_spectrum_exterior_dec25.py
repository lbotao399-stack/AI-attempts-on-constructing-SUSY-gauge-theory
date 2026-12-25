"""Exact finite checks of common spectral lists and exceptional quartets."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("check_overlap_spectrum_witness_dec25.py")))
matrix, minor, sign, subsets, pfaffian = [base[k] for k in
                                       ("matrix", "minor", "sign", "subsets", "pfaffian")]
counts = Counter()


def check(k, test):
    if not test:
        raise ArithmeticError(k)
    counts[k] += 1


def paired(c, s):
    # Direct positive-exponent complementary Pfaffians with the
    # complete same-chirality source contacts stripped off.
    check("circle", c*c+s*s == 1)
    d = [[c*c, 0, c*s, 0], [0, c*c, 0, c*s],
         [-c*s, 0, c*c, 0], [0, -c*s, 0, c*c]]
    charge = lambda i: (-1 if i < 2 else 1)*sign(i)
    pf = pfaffian(matrix(4, 4, lambda i, j: charge(i)*d[i ^ 1][j]))
    out = {}
    expected = {(): c*c, (0, 3): c*s, (1, 2): -c*s, tuple(range(4)): -s*s}
    for t in subsets(range(4)):
        pairs = [j for j in (0, 2) if j in t and j+1 in t]
        value = 0
        for selected in subsets(pairs):
            remaining = tuple(i for i in t if 2*(i//2) not in selected)
            complement = tuple(i for i in range(4) if i not in remaining)
            # Pf(C) = -1 in local order on this block.
            value -= sign(sum(remaining))*pf(complement)*prod(charge(i) for i in selected)
        check("local complement", value == expected.get(t, 0))
        if value:
            out[t] = value
    return out


def test(heights, plus_zero, minus_zero):
    blocks = [paired(c, s) for c, s in heights]
    # Mismatches can be unbalanced. Empty matching lines are added
    # on the smaller side to retain equal total Weyl dimensions.
    m = 2*(len(blocks)+max(plus_zero, minus_zero))
    kernel = [*range(2*len(blocks), 2*(len(blocks)+plus_zero)),
              *range(m+2*len(blocks), m+2*(len(blocks)+minus_zero))]
    coeffs = defaultdict(list)
    for choices in product(*(block.items() for block in blocks)):
        v = sign(minus_zero)*prod(term[1] for term in choices)
        rows = list(kernel)
        tags = [0]*(plus_zero+minus_zero)
        for i, (t, _) in enumerate(choices):
            rows.extend(2*i+j%2+m*(j//2) for j in t)
            tags.extend([heights[i][0]]*(len(t)//2))
        v *= sign(sum(i > j for i, j in combinations(rows, 2)))
        x = tuple(sorted(i for i in rows if i < m))
        y = tuple(sorted(i-m for i in rows if i >= m))
        check("forced charge", len(x)-len(y) == 2*(plus_zero-minus_zero))
        coeffs[len(x), len(y)].append((x, y, tuple(sorted(tags)), v))

    for (p, q), entries in coeffs.items():
        # Hold the opposite rows to coordinate vectors first, then
        # compare determinants with all rows freely mixed.
        for seed in (1, 3, 4):
            f = matrix(p, m, lambda i, j: (3*i+j*j+i*seed*j+j+seed**j) % 17-8)
            g = matrix(q, m, lambda i, j: (j**3+i**2*j+seed*i*j+j*i*i*i) % 19-9)
            by_label = Counter()
            by_subset, symbols = Counter(), {}
            for x, y, tags, v in entries:
                check("one list per opposite subset", symbols.setdefault(y, tags) == tags)
                partial = v*minor(f, range(p), x)
                by_subset[y] += partial
                by_label[tags] += partial*minor(g, range(q), y)
            var = sum(map(abs, by_label.values()))
            bound = sum(x*x for x in by_subset.values())
            bound *= prod(sum(x*x for x in row) for row in g)
            check("partial exterior bound", var*var <= bound)
            counts["positive on a kernel"] += int(bool(kernel) and bool(var))
            counts["multiple lists"] += int(sum(x != 0 for x in by_label.values()) > 1)

    # Row multiplier 1/2. Each match costs omega = 1/4 in the
    # coefficient. Include simultaneous exact kernels in every norm.
    omega = Q(1, 4)
    by_k = Counter()
    tiny = [i for i, (c, _) in enumerate(heights) if 0 < c <= Q(1, 16)]
    t = len(tiny)
    for (p, q), entries in coeffs.items():
        for x, y, tags, v in entries:
            k = sum(0 < c <= Q(1, 16) for c in tags)
            by_k[k] += v*v*omega**(p+q)
    ref = omega**(plus_zero+minus_zero)*prod(c*c+omega**2*s*s for c, s in heights)
    check("weighted square", sum(by_k.values()) == ref**2)
    z2 = Q(1, 16)**2/(omega**2*(1-Q(1, 16)**2))
    for k in range(2*t+1):
        check("omitted matches", by_k[k] <= comb(2*t, k)*z2**(2*t-k)*ref**2)
    if t == 1:
        i = tiny[0]
        result = sum(v for x, y, tags, v in coeffs[2, 2]
                     if sum(0 < c <= Q(1, 16) for c in tags) == 2)
        formula = 0 if kernel else -heights[i][1]**2*prod(
            c*c for j, (c, _) in enumerate(heights) if j != i)
        check("unique quartet", result == formula)
        counts["quartet killed by kernel"] += int(bool(kernel))
        counts["quartet survives"] += int(bool(result))


def filters():
    # The two internal entries of an ordered four-slot coefficient
    # are fixed even when both chirality directions occur internally.
    for z in range(1, 13):
        cross = lambda i, j: i//2 != j//2
        a = matrix(4, 4, lambda i, j: (i-j)*(1+z+i*j))
        h = matrix(4, 4, lambda i, j: (i-j)*(z*z+i+j)*int(cross(i, j)))
        raw, remove, target = map(pfaffian, (a, [[-v for v in row] for row in h],
            matrix(4, 4, lambda i, j: a[i][j]-h[i][j])))
        for t in subsets(range(4)):
            v = 0
            for e in subsets(t):
                other = tuple(i for i in t if i not in e)
                v += sign(sum(i > j for i in e for j in other))*remove(e)*raw(other)
            check("cross subtraction", v == target(t))
            if t in ((0, 1), (2, 3)):
                check("internal unchanged", v == raw(t))
            counts["nonzero filter changes"] += int(v != raw(t))


if __name__ == "__main__":
    a = (Q(3, 5), Q(4, 5))
    b = (Q(5, 13), Q(12, 13))
    u = (Q(80, 1601), Q(1599, 1601))
    for heights in ((), (a,), (u,), (a, a, b), (u, b, a), (u, u, a), (u, u, u)):
        for zeros in ((0, 0), (1, 1), (2, 0), (0, 2)):
            test(heights, *zeros)
    filters()
    for key in ("quartet killed by kernel", "quartet survives", "multiple lists",
                "positive on a kernel", "nonzero filter changes"):
        check("controls", counts[key] > 0)
    print("PASS", dict(sorted(counts.items())))
