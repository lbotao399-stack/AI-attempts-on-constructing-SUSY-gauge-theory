"""Exact finite checks of the ordered changes, string reduction and bracket.

Issue 305. Operator Li Botao. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Integer models of the algebra only. The overlap estimates are analytical.
"""

from functools import cache
from itertools import combinations, product
from random import Random

rng = Random(2712305)
basis = range(4)
pairs = tuple(combinations(basis, 2))


def mat(f, n=4):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def eye(n=4):
    return mat(lambda i, j: int(i == j), n)


def random_matrix(n=4):
    return mat(lambda i, j: rng.randint(-2, 2), n)


def mul(a, b):
    assert len(a) == len(b)
    cols = tuple(zip(*b))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols)
                 for row in a)


def add(a, b, sign=1):
    return mat(lambda i, j: a[i][j]+sign*b[i][j], len(a))


def series(ms):
    result = mat(lambda i, j: 0)
    for m in ms:
        result = add(result, m)
    return result


def minor(a, b, i, j):
    return a[i]*b[j]-a[j]*b[i]


def column():
    weights = random_matrix(2)
    return mat(lambda i, j: weights[i//4][j//4] * (i % 4 == j % 4), 8)


def profile():
    values = (random_matrix(), random_matrix())
    return mat(lambda i, j: values[i//4][i % 4][j % 4] if i//4 == j//4 else 0, 8)


def positions():
    """Two changes on the same original row, including equal birth steps."""
    checks = repeats = same = 0
    for _ in range(80):
        s, t = column(), column()
        st = mul(s, t)
        rows, terms = [], []
        for _ in range(2):
            x, y, z = profile(), profile(), profile()
            rows.append(mul(st, z)[0])
            terms.append((mul(x, st)[0], mul(add(mul(s, y), mul(x, s), -1), t)[0],
                          mul(s, add(mul(t, z), mul(y, t), -1))[0]))
        nonzero = False
        for i, j in combinations(range(8), 2):
            lhs = minor(*rows, i, j)
            rhs = sum(minor(a, b, i, j) for a, b in product(*terms))
            assert lhs == rhs
            assert minor(st[0], st[0], i, j) == 0
            same += sum(minor(terms[0][k], terms[1][k], i, j) != 0 for k in (1, 2))
            nonzero |= bool(lhs)
            checks += 1
        repeats += nonzero
    assert repeats > 50 and same > 0
    return checks, repeats, same


def overlap_factors():
    """Sampled spin matrices interleaved with a kernel that kills constant columns."""
    counts = [0, 0]
    for _ in range(32):
        a, b = random_matrix(), random_matrix()
        # Each block column has sum zero on the lifted flat test.
        d = mat(lambda i, j: (a, b)[j//4][i%4][j%4] * (1 if i < 4 else -1), 8)
        profiles = [profile() for _ in range(4)]
        direct = profiles[0]
        for g in profiles[1:]:
            direct = mul(mul(direct, add(eye(8), d, -1)), g)
        expansion = mat(lambda i, j: 0, 8)
        for mask in range(8):
            term = profiles[0]
            for k, g in enumerate(profiles[1:]):
                term = mul(mul(term, d) if mask >> k & 1 else term, g)
            expansion = add(expansion, term, (-1)**mask.bit_count())
            if mask:
                flat = mat(lambda i, j: profiles[0][i%4][j%4] if i//4 == j//4 else 0, 8)
                for k, g in enumerate(profiles[1:]):
                    site = mat(lambda i, j: g[i%4][j%4] if i//4 == j//4 else 0, 8)
                    flat = mul(mul(flat, d) if mask >> k & 1 else flat, site)
                for i in basis:
                    for j in range(8):
                        assert flat[i][j]+flat[i+4][j] == 0
                        counts[1] += 1
        assert expansion == direct
        counts[0] += 1
    return counts


def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s-1) & mask


def partitions(mask, k):
    """Each label independently chooses one of k ordered bins."""
    bits = [1 << i for i in range(mask.bit_length()) if mask >> i & 1]
    for assignment in product(range(k), repeat=len(bits)):
        bins = [0]*k
        for bit, b in zip(bits, assignment):
            bins[b] |= bit
        yield bins


def times(p, q):
    return [series(mul(p[a], q[b ^ a]) for a in subsets(b)) for b in range(len(p))]


def minus(p, q):
    return [add(a, b, -1) for a, b in zip(p, q)]


def bracket(p, q):
    return minus(times(q, p), times(p, q))


def action(g):
    """Infinitesimal alternating pair action, with original pair on the right."""
    return tuple(tuple(minor(g[i], eye()[j], k, l)+minor(eye()[i], g[j], k, l)
                       for i, j in pairs) for k, l in pairs)


def recover(t):
    def entry(i, j, k, l):
        a = pairs.index(tuple(sorted((i, j))))
        b = pairs.index(tuple(sorted((k, l))))
        return t[a][b] * (1 if (i < j) == (k < l) else -1)

    def value(i, k):
        if i != k:
            j = next(j for j in basis if j not in (i, k))
            return entry(k, j, i, j)
        j, l = [x for x in basis if x != i][:2]
        v = entry(i, j, i, j)+entry(i, l, i, l)-entry(j, l, j, l)
        assert v % 2 == 0
        return v // 2

    return mat(value)

zero = mat(lambda i, j: 0)
unit = eye()
nil = mat(lambda i, j: int((i, j) in ((0, 1), (2, 3))))
unit_hit = add(unit, nil)
unit_solve = add(unit, nil, -1)


def action_sum(p, q, mask, i, j):
    """Apply q first, then p, to a two-letter word with disjoint labels."""
    result = [0]*len(pairs)
    for s in subsets(mask):
        a, b = q[s], p[mask ^ s]
        ab = mul(a, b)
        for pos, (k, l) in enumerate(pairs):
            result[pos] += (minor(ab[i], unit[j], k, l)+minor(unit[i], ab[j], k, l)
                            + minor(a[i], b[j], k, l)+minor(b[i], a[j], k, l))
    return result


def trial(n):
    fields = range(1 << n)
    sources = [[random_matrix() for _ in fields] for _ in range(3)]
    blocks = [unit_hit]+[random_matrix() for _ in fields[1:]]
    left = [random_matrix() for _ in fields]
    middle = [random_matrix() for _ in fields]

    def hit(mask, a):
        return mul(blocks[mask], a)

    def chain(mask, matrices):
        """One model multilinear map per string and additional hit list."""
        if len(matrices) == 1:
            return hit(mask, matrices[0])
        result = left[mask]
        for m in matrices:
            result = mul(mul(result, m), middle[mask])
        return result

    @cache
    def raw(w, mask):
        return series(chain(a[-1], [sources[u][s] for u, s in zip(w, a)])
                      for a in partitions(mask, len(w)+1))

    g = [[raw((x,), b) for b in fields] for x in range(3)]

    @cache
    def target(w, mask):
        if not w:
            return unit if mask == 0 else zero
        return series(mul(g[w[0]][a], target(w[1:], mask ^ a)) for a in subsets(mask))

    @cache
    def correction(w, mask):
        if not mask:
            return zero
        old = series(hit(mask ^ a, correction(w, a)) for a in subsets(mask) if a != mask)
        return mul(unit_solve, add(add(target(w, mask), raw(w, mask), -1), old, -1))

    def completed(w, mask):
        return add(raw(w, mask), series(hit(mask ^ a, correction(w, a))
                                        for a in subsets(mask)))

    def independent(w, mask):
        # Allocate each label directly to one of the b inputs or b hits.
        terms = []
        for a in partitions(mask, 2*len(w)):
            out = unit
            for v, u, t in zip(w, a[::2], a[1::2]):
                out = mul(out, hit(t, sources[v][u]))
            terms.append(out)
        return series(terms)

    checked = needed = signs = 0
    for w in [(0,), (0, 1), (1, 0), (0, 1, 2), (2, 0, 2)]:
        for b in fields:
            assert target(w, b) == independent(w, b)
            assert completed(w, b) == (target(w, b) if b else raw(w, b))
            if not b or len(w) == 1:
                assert correction(w, b) == zero
            needed += correction(w, b) != zero
            checked += 1

    p, q, r = g
    pq = bracket(p, q)
    jacobi = [bracket(p, bracket(q, r)), bracket(q, bracket(r, p)), bracket(r, pq)]
    detector = mat(lambda i, j: int(i == j)+2*int(i == 0 and j == 2), 6)
    inv = mat(lambda i, j: int(i == j)-2*int(i == 0 and j == 2), 6)
    for b in fields:
        assert series(t[b] for t in jacobi) == zero
        defect = add(add(raw((1, 0), b), raw((0, 1), b), -1), pq[b], -1)
        measured = mul(detector, action(defect))
        assert recover(mul(inv, measured)) == defect
        expected = action(pq[b])
        for col, (i, j) in enumerate(pairs):
            a = action_sum(p, q, b, i, j)
            c = action_sum(q, p, b, i, j)
            assert [x-y for x, y in zip(a, c)] == [row[col] for row in expected]
            signs += a != c
    assert needed and signs
    return checked, needed, signs, len(fields)


def main():
    assert mul(unit_solve, unit_hit) == unit
    print("Ordered minors, surviving repetitions and common births", *positions())
    print("Ordered kernel expansions and flat entries", *overlap_factors())
    trials = [trial(i) for _ in range(4) for i in range(1, 5)]
    print("Partitions, needed corrections, nonzero brackets and recovered matrices",
          *(sum(column) for column in zip(*trials)))


if __name__ == "__main__":
    main()
