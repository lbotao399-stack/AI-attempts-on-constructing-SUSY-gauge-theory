"""Independent rational checks for the tail product, dual and constants."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

counts = Counter()


def test(label, ok):
    if not ok:
        raise AssertionError(label)
    counts[label] += 1


def scalar(x):
    n = len(x)
    ids = range(n)
    subsets = [(u, prod(x[i] for i in u), sum(x[i] for i in ids if i not in u))
               for k in range(n+1) for u in combinations(ids, k)]
    levels = sorted(x, reverse=True)
    costs = [1+sum(levels[k:]) for k in range(n+3)]
    stack = 1
    for k in range(n+2):
        base = [(u, w, s) for u, w, s in subsets if len(u) <= k]
        t = sum(w for _, w, _ in base)
        next_t = sum(w for u, w, _ in subsets if len(u) <= k+1)
        d = costs[k]
        test("minimum", d == 1+min(s for _, _, s in base))
        test("layer", next_t <= d*t <= (k+1)*next_t)
        test("tail power", d**k <= stack)
        test("product", t <= stack <= factorial(k)*t)
        stack *= d
        threshold = levels[k] if k < n else 0
        dual = lambda v: 1+sum(min(y, v) for y in x)-k*v
        test("attainment", dual(threshold) == d)
        test("dual bound", max(map(dual, (*x, F(0), F(1, 7), 17))) == d)
        # Include non-integral, unsaturated and repeated cutoff levels.
        for z in [(F(min(n, k), n),)*n if n else (),
                  tuple(F(int(i < k)+int(n-1-i < k), 2) for i in ids)]:
            loss = [y*(1-r) for y, r in zip(x, z)]
            left = sum(w*(1+sum(loss[i] for i in ids if i not in u))
                       for u, w, _ in base)
            right = t+sum(w*sum(1-z[i] for i in u)
                          for u, w, _ in subsets if len(u) <= k+1)
            test("fractional incidence", left == right)
            test("fractional sandwich", next_t <= left <= (1+sum(loss))*t)
            test("weak duality", d <= 1+sum(loss))


def constants():
    q = 16
    test("integer constants", 46**8 < factorial(q) < 47**8 < 2*factorial(q) < 51**8)
    n = 1 << 16
    t = sum(comb(n, k) for k in range(q+1))
    test("46 fails", prod(n+1-k for k in range(q)) > 46**8*t)
    # Under the positive sea a zero quartet carries m^2. A single undamped
    # trace squared can diverge while the degree price is uniformly bounded.
    b = F(1, 2)
    for j in (4, 10, 50, 200):
        m = F(1, 2**j)
        t0, t4 = (1+b**4)**4, (1+(b/m)**4)**4
        # Two configurations. Each mass-m vacuum is the fourth root of
        # det(A* A). Check bounds after clearing eighth roots.
        test("ordinary vacuum", 1 < 1+m**2 <= 2)
        test("quartet", t0 <= 2**8 and m**16*t4 <= 1)
        test("single trace too expensive", m**2*(1+4*(b/m)**4)**2 >= 16*b**8/m**6)
        test("skipping everything", (1+(b/m)**4)**q > 51**8*(1+(b/m)**4))


if __name__ == "__main__":
    for n in range(8):
        for x in combinations_with_replacement((F(0), F(1, 4), F(1), F(5, 2)), n):
            scalar(x)
    constants()
    print("PASS", sum(counts.values()), "exact checks", dict(sorted(counts.items())))
