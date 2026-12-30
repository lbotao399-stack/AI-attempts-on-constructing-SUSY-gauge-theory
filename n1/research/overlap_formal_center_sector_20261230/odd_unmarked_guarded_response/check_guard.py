"""Small exact geometry and mask tests. Sides and lengths here test identities only."""
from itertools import combinations, product
from functools import lru_cache
import json

AXES = range(4)
PAIRS = list(combinations(AXES, 2))
SIDE, L = 8, 3


def step(x, i, n=SIDE):
    return tuple((u + (i == j)) % n for j, u in enumerate(x))


def cases():
    for b in product((0, 1), repeat=6):
        p = b[0]*b[5] - b[1]*b[4] + b[2]*b[3]
        cols = [0]*4
        for (i, j), bit in zip(PAIRS, b):
            cols[i] |= bit << j
            cols[j] |= bit << i
        image = {a ^ c ^ e ^ f for a, c, e, f in product(*[(0, t) for t in cols])}
        assert (p % 2 == 1) == (len(image) == 16)
        if len(image) == 16:
            yield {pair for pair, bit in zip(PAIRS, b) if bit}


def curls(B):
    # A/pi in units 1/m^2, m = side/2.  F in units of 1/m.
    m = SIDE//2
    w = [int(i < SIDE//4 or i >= 3*SIDE//4) for i in range(SIDE)]
    f = [sum(w[:i]) for i in range(SIDE)]
    assert sum(w) == m

    @lru_cache(maxsize=None)
    def angle(x, j):
        return (w[x[j]] * sum(f[x[i]] for i in range(j) if (i, j) in B)
                - m * (x[j] == SIDE-1) * sum(f[x[k]] for k in range(j+1, 4)
                                             if (j, k) in B))

    count = 0
    for x in product(range(SIDE), repeat=4):
        if not any(w[v] for v in x):
            assert all(angle(x, j) == 0 for j in AXES)
        for i, j in PAIRS:
            curl = angle(x, i)+angle(step(x, i), j)-angle(step(x, j), i)-angle(x, j)
            sheet = (x[i] == x[j] == SIDE-1)
            assert curl + m*m*sheet*((i, j) in B) == w[x[i]]*w[x[j]]*((i, j) in B)
            count += 1
    return count


def signs(B):
    # Ordinary shifted periods, odd side ratio to n0
    n0 = 32
    n = 3*n0
    count = 0
    for x in range(-3*L*n, 3*L*n + 1):
        p = (x+(L-1)//2)//L
        assert (x+(L*n//n0-1)//2)//(L*n) == (p+(n//n0-1)//2)//n
        count += 1
    # Ordered group discrepancy is independent of base vertex
    bits = list(product(range(2), repeat=4))
    def pair(x, y):
        return sum(x[i]*y[j] for i, j in B) % 2
    for a, c in product(bits, repeat=2):
        delta = tuple(x ^ y for x, y in zip(a, c))
        for v in bits:
            vc = tuple(x ^ y for x, y in zip(v, c))
            assert (pair(a, vc) ^ pair(c, v) ^ pair(delta, v)) == pair(a, c)
            count += 1
    return count


def masks():
    # Realize the small two-cell stencil with centered projection.
    e = ((1, 0, 0, 0), 0)
    def face(i):
        return [e, (step(e[0], 0), i), (step(e[0], i), 0), (e[0], i)]
    q, p = face(1), face(2)
    assert set(q) & set(p) == {e}
    def potential(x):
        return int(tuple((r+1)//L for r in x) == (1, 0, 0, 0))
    values = []
    for mask in product(range(2), repeat=4):
        z = sum(s*(1-h)*(potential(step(x, i))-potential(x))
                for (x, i), h, s in zip(p, mask, [1, 1, -1, -1]))
        assert z == mask[2]-mask[0]
        values.append(z)
    assert values[8] == -1
    return {str(k): values.count(k) for k in [-1, 0, 1]}


def main():
    family = list(cases())
    assert len(family) == 28
    print(json.dumps(dict(odd=len(family), masks=masks(),
                          signs=sum(map(signs, family)),
                          curls=sum(map(curls, family))),
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
