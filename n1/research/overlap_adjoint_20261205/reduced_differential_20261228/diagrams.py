"""Exact, short witnesses for the two N=14 arrows in the shell comparison.

All entries are integers. A graph encodes an explicit invariant polynomial,
using the color volume/dot tensors and epsilon edges on the two derivative
coordinates. No choice of a basis of invariant polynomials is necessary.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("assertions required")


def atom(a, b, u):
    # Rank first by derivative order, then by the number b of derivatives
    # in direction two, then by the Cartesian color u.
    d = a+b
    return 3*(d*(d+1)//2+b)+u


def decode(k):
    t, u = divmod(k, 3)
    d = (isqrt(8*t+1)-1)//2
    b = t-d*(d+1)//2
    return d-b, b, u


def sign(n):
    return 1-2*(n % 2)


@lru_cache(None)
def colors(m):
    # First a volume when m is odd, then consecutive dots.
    triples = [((), 1)]
    if m % 2:
        triples = [((i, (i+j) % 3, (i-j) % 3), j)
                   for i in range(3) for j in (1, -1)]
    return [(t+tuple(u for c in v for u in (c, c)), k)
            for t, k in triples for v in product(range(3), repeat=(m-len(t))//2)]


def invariant(r, h, graph):
    m = r+h
    degree = [0]*m
    powers = {(0,)*m: 1}
    assert len(graph) == 2*(7-h) and h in (0, 1)
    for i, j in zip(graph[::2], graph[1::2], strict=True):
        assert 0 <= i < j < m
        degree[i] += 1
        degree[j] += 1
        new = defaultdict(int)
        for exps, c in powers.items():
            for slot, coeff in ((j, c), (i, -c)):
                k = exps[:slot]+(exps[slot]+1,)+exps[slot+1:]
                new[k] += coeff
        powers = new
    assert all(degree[:r])
    out = defaultdict(int)
    for exps, c in powers.items():
        if c == 0:
            continue
        base = [atom(d-b, b, 0) for d, b in zip(degree, exps)]
        for z, t in colors(m):
            mask, n = 0, 0
            for k in range(r):
                a = base[k]+z[k]
                if mask & (1 << a):
                    break
                n += (mask >> a).bit_count()
                mask |= 1 << a
            else:
                even = base[r]+z[r] if h else -1
                out[mask, even] += sign(n)*t*c
    return {w: v for w, v in out.items() if v}


@lru_cache(None)
def splits(k, even):
    # Original derivative convention, [e_i,e_{i+1}]=e_{i+2} cyclically.
    a, b, u = decode(k)
    x, y = (u+1) % 3, (u+2) % 3
    out = []
    for i in range(a+1):
        for j in range(b+1):
            if i+j == 0 or (not even and i+j == a+b):
                continue
            c = comb(a, i)*comb(b, j)
            out.append((atom(i, j, x), atom(a-i, b-j, y), c))
            if even:
                out.append((atom(i, j, y), atom(a-i, b-j, x), -c))
    return out


def derivative(p):
    out = defaultdict(int)
    for (mask, even), c in p.items():
        w, left = mask, 0
        while w:
            bit = w & -w
            rest = mask ^ bit
            for x, y, coeff in splits(bit.bit_length()-1, False):
                add = (1 << x) | (1 << y)
                if rest & add:
                    continue
                n = left + (x > y) + (rest >> x).bit_count() + (rest >> y).bit_count()
                out[rest | add, even] += sign(n)*c*coeff
            left += 1
            w ^= bit
        if even >= 0:
            for x, y, coeff in splits(even, True):
                if mask & (1 << x):
                    continue
                n = left+(mask >> x).bit_count()
                out[mask | (1 << x), y] += sign(n)*c*coeff
    return {w: v for w, v in out.items() if v}

def weights():
    # Track N-r, bounded by six for N=14, r=8. The weights here are for
    # a diagonal Cartan basis, unrelated to the Cartesian minor rows.
    counts = {(0, 0, 0, 0, 0): 1}
    for even in (0, 1):
        for d in range(1-even, 8-3*even):
            cost = d+3*even-1
            for b in range(d+1):
                for c in (-2, 0, 2):
                    prev = counts.copy()
                    for (r, h, t, i, j), v in prev.items():
                        for n in range(1, 4 if even else 2):
                            a = r+n*(1-even)
                            e = t+n*cost
                            if a > 8 or e > 6:
                                break
                            key = a, h+n*even, e, i+c*n, j+(d-2*b)*n
                            counts[key] = counts.get(key, 0)+v
    for h in range(4):
        dims = [counts.get((8, h, 6, i, j), 0)
                for i, j in ((0, 0), (2, 0), (0, 2), (2, 2))]
        yield dims, dims[0]-dims[1]-dims[2]+dims[3]


@lru_cache(None)
def change(k, op):
    a, b, u = decode(k)
    if op == 3 and a:
        return atom(a-1, b+1, u), a
    if op == 4 and b:
        return atom(a+1, b-1, u), b
    if op < 3 and op != u:
        return atom(a, b, 3-op-u), (1 if (u-op) % 3 == 1 else -1)
    return 0, 0


def rotate(v, op):
    # Verify the three color and both spin annihilations directly.
    out = defaultdict(int)
    for (w, e), c in v.items():
        mask, left = w, 0
        while mask:
            bit = mask & -mask
            x, a = change(bit.bit_length()-1, op)
            rem = w ^ bit
            if a and not rem & (1 << x):
                n = left+(rem & ((1 << x)-1)).bit_count()
                out[rem | (1 << x), e] += a*c*sign(n)
            mask ^= bit
            left += 1
        if e >= 0:
            x, a = change(e, op)
            if a:
                out[w, x] += a*c
    return {w: c for w, c in out.items() if c}


def determinant(matrix):
    # Bareiss elimination. Assert every division is exact.
    a = [row[:] for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    sg, den = 1, 1
    for i in range(n-1):
        k = next((l for l in range(i, n) if a[l][i]), None)
        if k is None:
            return 0
        if k != i:
            a[k], a[i] = a[i], a[k]
            sg = -sg
        for l in range(i+1, n):
            for j in range(i+1, n):
                num = a[i][i]*a[l][j] - a[l][i]*a[i][j]
                a[l][j], rem = divmod(num, den)
                assert not rem
        den = a[i][i]
    return sg*a[-1][-1] if n else 1


# Columns are explicit contractions. Rows are ordinary output monomials.
# Format: odd count, even count, pairs of spin endpoints, odd mask, even id.
WITNESSES = """
8 1 030513262747 38392 1
8 0 03050712142657 59360 -1
8 0 01020516242734 361432 -1
8 0 02040714233567 102368 -1
8 0 02132447565667 460264 -1
8 0 07131517234556 105392 -1
8 0 01162735475667 362992 -1
8 0 05071523354646 105840 -1
8 0 04122734364547 1073938936 -1
8 0 02061315164747 348656 -1
8 0 02031325465767 17433080 -1
7 1 010315252546 101104 2
7 1 030512364646 299480 1
7 1 041416253447 34776 6
7 1 020614252637 36312 8
7 1 010217234546 303600 2
7 1 021623245667 328184 8
7 1 041213253656 46312 0
7 1 041524343546 344536 2
7 1 012335354647 332272 2
7 1 010523454556 38384 5
7 1 040613162356 44000 1
7 1 060717253437 303576 0
7 1 021617354567 38864 0
7 1 011316244567 43256 8
7 0 05132326343646 17073632 -1
7 0 04051216345656 363456 -1
7 0 04061316242526 366984 -1
7 0 01030414243456 17336776 -1
7 0 01050615233445 381040 -1
7 0 03061324343556 68719520088 -1
7 0 05061313243456 2299056 -1
7 0 01010206142534 492720 -1
7 0 04121216233456 468360 -1
7 0 02030305142656 2212632 -1
7 0 03040515263446 134762728 -1
7 0 03051414232646 492144 -1
7 0 01011523263646 2198352 -1
7 0 04151625344546 134514032 -1
7 0 06132324252634 1073947032 -1
7 0 03151623233545 1342210424 -1
7 0 05121324263446 1073939400 -1
7 0 02030516163435 17435104 -1
7 0 01030406121534 1208025464 -1
7 0 01020315232456 21037928 -1
7 0 03051623254556 369504 -1
7 0 02040513143546 950728 -1
7 0 01121415253436 17441176 -1
7 0 02061215243636 1073856744 -1
7 0 02040514152635 1073841120 -1
7 0 01030423254656 18883552 -1
7 0 04131324264656 1073832400 -1
7 0 02031515353645 467784 -1
7 0 02030513163456 349120 -1
7 0 06132426344546 21039344 -1
7 0 02030514153636 1073842632 -1
7 0 02040514163445 2458024 -1
7 0 02051313242634 365472 -1
7 0 02142434364545 35184372187624 -1
7 0 04152425343436 1207992760 -1
7 0 01132525263435 136839656 -1
"""


def certify():
    tested = 0
    for even in (False, True):
        for d in range(1-int(even), 15-2*int(even)):
            for b, u in product(range(d+1), range(3)):
                k = atom(d-b, b, u)
                assert decode(k) == (d-b, b, u)
                w = (0, k) if even else (1 << k, -1)
                assert not derivative(derivative({w: 1}))
                tested += 1
    print("Generator squares", tested)
    data = defaultdict(list)
    for line in WITNESSES.strip().splitlines():
        r, h, g, x, y = line.split()
        data[int(r), int(h)].append((tuple(map(int, g)), (int(x), int(y))))
    assert set(data) == set(product((7, 8), (0, 1)))
    for h, (dims, dim) in enumerate(weights()):
        print("h", h, "weights", dims, "singlets", dim)
        total = 0
        for r in (7, 8):
            graph_rows = data.get((r, h), [])
            if not graph_rows:
                continue
            images = []
            for graph, _ in graph_rows:
                v = invariant(r, h, graph)
                assert v and all(not rotate(v, op) for op in range(5))
                image = derivative(v)
                assert image and all(not rotate(image, op) for op in range(5))
                assert not derivative(image)
                images.append(image)
            matrix = [[v.get(w, 0) for v in images] for _, w in graph_rows]
            value = determinant(matrix)
            assert value
            if len(matrix) > 1:
                assert determinant([matrix[0]]+matrix[:-1]) == 0
            else:
                assert determinant([[0]]) == 0
            print("r", r, "size", len(matrix), "det", value)
            total += len(matrix)
        assert total == dim
    print("Exact integer certificate PASS")


if __name__ == "__main__":
    certify()
