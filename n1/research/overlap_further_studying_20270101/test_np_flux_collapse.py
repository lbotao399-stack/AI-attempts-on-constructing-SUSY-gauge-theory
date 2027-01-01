"""Exhaust a signed marked packing with two independently merged clusters."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

# A row is (label mask, exceptional support, regular read, integer weight).
# Labels are odd. Put the odd coefficients at the left in increasing order.
rows = [(1, 0, 8, 2), (2, 0, 2, 3), (4, 0, 1, -2), (3, 0, 0, 5),
        (1, 1, 0, -1), (2, 2, 0, 3), (6, 4, 0, 2),
        (8, 0, 1, 2), (16, 0, 16, -3), (8, 8, 0, 1), (16, 2, 0, 2),
        (24, 16, 0, 5), (12, 0, 32, 7), (17, 32, 0, -3),
        (34, 16, 0, 3), (32, 0, 16, -2), (32, 1, 0, 4),
        (0, 4, 0, 3), (0, 8, 0, -1), (0, 10, 0, 2)]
clusters = ((7, 1), (24, 16))
full = 63


def subsets(seq):
    for n in range(len(seq)+1):
        yield from combinations(seq, n)


def legal(ids):
    labels = support = 0
    for i in ids:
        lab, ex, _, _ = rows[i]
        if lab & labels or ex & support:
            return False
        labels |= lab
        support |= ex
    return True


def sign(ids):
    order = [j for i in ids for j in range(6) if rows[i][0] >> j & 1]
    return (-1)**sum(a > b for a, b in combinations(order, 2))


def labels(ids):
    return sum(rows[i][0] for i in ids)


def packing(ids, clump=False):
    support = 0
    for i in ids:
        support |= rows[i][1]
    if clump and support:
        support |= next(o for c, o in clusters if not (labels(ids) & ~c))
        for i in ids:
            support |= rows[i][2]
    return support


def components(blocks):
    # Independent evaluation of the enlarged exclusion graph by closure.
    pending = list(blocks)
    while pending:
        ids, support = pending.pop()
        while True:
            j = next((j for j, (_, s) in enumerate(pending) if support & s), None)
            if j is None:
                break
            more, s = pending.pop(j)
            ids += more
            support |= s
        yield ids, support


inner = [[i for i, (l, *_) in enumerate(rows) if l and not (l & ~c)]
         for c, _ in clusters]
outer = sorted(set(range(len(rows))).difference(*inner))
original = {}
for ids in subsets(range(len(rows))):
    if labels(ids) == full and legal(ids):
        original[ids] = sign(ids)*prod(rows[i][3] for i in ids)
merged = {}
partial = connected = lost = 0
choices = [[s for s in subsets(group) if legal(s)] for group in inner+[outer]]
for a, b, outside in product(*choices):
    ids = a+b+outside
    if labels(ids) != full or not legal(ids):
        continue
    blocks = [(s, packing(s, True)) for s in (a, b) if s]
    blocks += [((i,), packing((i,))) for i in outside]
    parts = list(components(blocks))
    partial += any(0 < labels(s) < c for s, (c, _) in zip((a, b), clusters))
    connected += len(parts) < len(blocks)
    lost += any(s & t for (_, s), (_, t) in combinations(blocks, 2))
    ordered = sum((x for x, _ in parts), ())
    key = tuple(sorted(ordered))
    # Reorder both the odd labels and the odd coefficients.
    coeff = (-1)**sum(rows[i][0].bit_count()*rows[j][0].bit_count()
                       for i, j in combinations(ordered, 2) if i > j)
    assert key not in merged
    merged[key] = coeff*sign(ordered)*prod(rows[i][3] for i in ordered)
    # Terminal exponent, in units of theta: full, proper + outer, all outer.
    for s, (c, _) in zip((a, b), clusters):
        extra = (c & labels(outside)).bit_count()
        assert Q(labels(s) == c)+extra >= 1
assert merged == original
assert min(partial, connected, lost) > 0

# Twice-weight cuts through 100. Estimate before coefficient subpowers.
for twice in range(6, 201):
    b, eps = Q(twice, 2), Q(1, 100)
    u = b+Q(1, 2)
    error = 4+(u-4+2*eps)-u-1+Q(3, 200)
    assert error < -Q(9, 10)
    for excess in range(1, 12):
        assert (u-4+2*eps)+(4-(u+excess)+eps) < -Q(9, 10)
    assert (u-4+2*eps)+(4-u+eps) > 0  # must retain this slot
print(f"Flux: {len(original)} signed terms, {partial} partial, {connected} joined, 195 cuts")
