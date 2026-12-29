"""Integer and rational tests for the spatial hierarchy. No data files."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


def check(value, why):
    if not value:
        raise ValueError(why)


# Units of 1/32. Include wraparound, actual coincidences and the upper cap.
PERIOD = 96
ONE = 32
SITES = ((0, 0), (1, 95), (13, 28), (94, 4), (50, 74), (3, 39))


def circle(x, y):
    r = abs(x - y) % PERIOD
    return min(r, PERIOD - r)


def distance(x, y):
    return min(ONE, max(1, sum(circle(u, v) for u, v in zip(x, y))))


DIST = [[distance(x, y) for y in SITES] for x in SITES]


@lru_cache(None)
def earlier(y):
    if not y:
        return 1
    return earlier(y[:-1]) * min((DIST[y[-1]][z] for z in y[:-1]), default=ONE)


@lru_cache(None)
def nearest(y):
    return tuple(min((DIST[x][z] for j, z in enumerate(y) if i != j), default=ONE)
                 for i, x in enumerate(y))


def tree_check(y, h):
    m = len(y)
    if m < 2:
        return 0
    # Ties are broken on undirected edges. Repeated sites still carry
    # distinct labels. The remaining edges connect the components.
    edges = sorted((DIST[y[i]][y[j]], i, j) for i in range(m) for j in range(i))
    choice = [min(e for e in edges if i in e[1:]) for i in range(m)]
    forest = sorted(set(choice))
    parent = list(range(m))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    lengths, roots = [], 0
    for l, i, j in forest + edges:
        a, b = root(i), root(j)
        if a == b:
            continue
        parent[a] = b
        lengths.append(l)
        if choice[i] == choice[j] == (l, i, j):
            roots += 1
            check(h[i] == h[j], ("prefix tie", y, h))
    check(m - len(forest) == roots and roots > 0, ("mutual pairs", y))
    d = sorted(min(DIST[y[i]][z] for z in y[:i]) for i in range(1, m))
    check(len(lengths) == len(d) and all(x <= (m-1)*t for x, t in zip(d, sorted(lengths))),
          ("ordered tree bound", y, d, lengths))
    leftovers = [i for i, (_, a, b) in enumerate(choice) if choice[a] != choice[b]]
    # The scale factors use d/ONE, h/ONE, with at most a twofold
    # change of each length within its own bin.
    lhs = earlier(y)**2 * ONE**len(leftovers)
    rhs = ((2*(m-1))**(2*(m-1)) * ONE**m * prod(h) * prod(h[i] for i in leftovers))
    check(lhs <= rhs, ("scale saving", y))
    return roots


def metric_tests():
    counts = [0, 0, 0, 0]
    for m in range(6):
        for y in product(range(len(SITES)), repeat=m):
            left, distances = earlier(y), nearest(y)
            check(sum(2 * new < old for new, old in zip(distances, nearest(y[:-1]))) <= 1,
                  ("double loss", y))
            check(left ** 2 <= (2 ** (m * (m - 1) // 2)) * ONE ** m * prod(distances),
                  ("nearest price", y))
            h = [1 << (a.bit_length() - 1) for a in distances]
            check(all(max(h[i], h[j]) <= DIST[y[i]][y[j]]
                      for i in range(m) for j in range(i)), ("bin eligibility", y))
            check(left ** 2 <= (2 ** (m * (m + 1) // 2)) * ONE ** m * prod(h), ("bin price", y))
            counts[3] += tree_check(y, h)
            counts[0] += 1
            counts[1] += int(len(set(y)) < m)
            for mask in range(1 << m):
                a = tuple(i for j, i in enumerate(y) if mask >> j & 1)
                b = tuple(i for j, i in enumerate(y) if not (mask >> j & 1))
                check(left <= earlier(a) * earlier(b), ("separate factors", y, mask))
                counts[2] += 1
    return counts


def grid_checks():
    # 1D cell tests in units of 1/64 of the shortest cell. The same
    # argument in four dimensions uses the product of the shifts.
    period = 64 * 64 * 8
    lower = 64 * 64
    sites = (0, 1, 4500, 8820, 16430, 26690, period - 3)
    cells = (lower, 2 * lower, 4 * lower)
    count = 0
    for h, k in product(cells, repeat=2):
        if k > h:
            continue
        u, v = h // 64, k // 64
        for x, y in product(sites, repeat=2):
            dist = min(abs(x - y), period - abs(x - y))
            if h > lower and dist < h:
                continue
            success = 0
            for r, t in product(range(4), repeat=2):
                s, q = u * r // 4, v * t // 4
                X, Y = (x - s) // u, (y - q) // v
                bx, by = x - (u * X + s), y - (v * Y + q)
                if not (u <= 4 * bx <= 3 * u and v <= 4 * by <= 3 * v):
                    continue
                success += 1
                if h == lower:
                    continue
                hit = set()
                # Exhaust every earlier cell meeting this interval on the cover.
                a = v * Y + q
                for j in range((a-s)//u - 18, (a-s)//u + 19):
                    lo = s + j * u
                    if 5 * max(0, a - lo - u, lo - a - v) <= h:
                        hit.add(j % (period // u))
                check(X % (period // u) not in hit, ("designated bit", x, y, h, k))
                check(1 <= len(hit) <= 29, ("coarser bit count", hit))
            check(success >= 4, ("shift probability", x, y, h, k))
            count += 1
    return count


def width_checks():
    cnt = 0
    for m in range(2, 6):
        for h in product((Q(1), Q(1, 2), Q(1, 8), Q(1, 32)), repeat=m):
            for k in range(6):
                a = Q(1, 2 ** k)
                cost = lambda u: prod(u * (1 + u / w) for w in h)
                check(3 ** m * cost(a / 3) <= cost(a), ("contraction", h, k))
                check(cost(a) * prod(h) <= a**4 * (1 + max(h)/a)**m, ("scalar", h, k))
                cnt += 1
    return cnt


if __name__ == "__main__":
    n, diagonal, splits, pairs = metric_tests()
    print(f"PASS {n} tuples including {diagonal} coincidences, {splits} splits, {pairs} mutual pairs, "
          f"{grid_checks()} eligible grid cases, {width_checks()} width cases")
