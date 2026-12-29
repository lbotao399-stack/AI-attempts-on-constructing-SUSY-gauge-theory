"""Rational margins, face subset ownership, nested witnesses and clamped ties."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


def need(flag, context):
    if not flag:
        raise ValueError(context)


count = Counter()
rng = Random(2026122908)
for t in (Q(1, 2), Q(1, 7), Q(1, 2**24)):
    for ratio in (1, Q(101, 100), 2, Q(799, 100), 8, 12, 10**5):
        r = ratio * t
        energy = r*r/2
        for beta in (Q(0), Q(1, 32), Q(1, 8)):
            price = energy-beta*t*r
            need(price >= 3*energy/4, "weak reserve")
            if r >= 8*t:
                price -= 15*energy/16
            need(price >= t*t/64 and price >= energy/32, "tilt reserve")
            count["prices"] += 1
need(Q(15,16)*3*Q(62,81) == Q(155,72) > Q(17,8), "slope")
need(Q(3,4) < Q(15,16), "tilting every failed face cannot use this argument")


def multiply(a, b):
    c = Counter()
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                c[i | j] += x*y
    return c


# A face outside D contributes the constant. For a face in
# several stored halos use only the pre-merge owner.
for _ in range(341):
    n = rng.randrange(1, 10)
    weights = [rng.randrange(1, 57) for _ in range(n)]
    ownership = [rng.randrange(4) for _ in range(n)]
    groups = [{0: 1} for _ in range(4)]
    for i, w in enumerate(weights):
        owner = ownership[i]
        groups[owner] = multiply(groups[owner], {0: 1, 1 << i: w-1})
    rng.shuffle(groups)
    left, right = multiply(*groups[:2]), multiply(*groups[2:])
    whole = multiply(left, right)
    need(sum(whole.values()) == prod(weights), "tilt evaluation")
    need(sum(multiply(whole, whole).values()) == prod(2*w-1 for w in weights),
         "square-zero product")
    count["nonmultiplicative"] += int(sum(whole.values())**2 != sum(multiply(whole, whole).values()))
    count["subsets"] += len(whole)
need(count["nonmultiplicative"] > 320, "missing negative control")

for n in range(2, 7):
    edges = tuple(combinations(range(n), 2))
    matrix = [[-1]*n for _ in range(n)]
    levels = 4 if n <= 4 else 3 if n == 5 else 2
    for distances in product(range(levels), repeat=len(edges)):
        for (i, j), d in zip(edges, distances):
            matrix[i][j] = matrix[j][i] = d
        # Clamped values allow coincidences with several exact ties.
        dest = [min((row[j], j) for j in range(n) if i != j)[1]
                for i, row in enumerate(matrix)]
        for start in range(n):
            x = start
            for _ in range(n):
                x = dest[x]
            need(dest[dest[x]] == x, "cycle longer than two")
        count["graphs"] += 1
        # Set the final vertex aside as the extra marked position,
        # or use only ordinary positions.
        for marked in (False, True):
            m = n - int(marked)
            blocks = [rng.randrange(3) for _ in range(m)]
            rho = min([levels] + [matrix[i][j] for i, j in combinations(range(m), 2)
                                   if blocks[i] != blocks[j]])
            mutual = [(i, j) for i, j in enumerate(dest)
                      if i < j and dest[j] == i and matrix[i][j] < rho]
            seen = set()
            price = 0
            for i, j in mutual:
                need(i not in seen and j not in seen, "not disjoint")
                seen.update((i,j))
                if j < m:
                    need(blocks[i] == blocks[j], "crossing pair")
                    price += 1
                else:
                    count["marked_cycles"] += 1
            need(price <= sum(k//2 for k in Counter(blocks).values()), "pair price")
            count["ordinary_cycles"] += price
            count["partitions"] += 1
need(count["marked_cycles"] > 100 and count["ordinary_cycles"] > 100, "trivial samples")
# In an equidistant triangle inconsistent local ties can force a 3-cycle.
bad = [1, 2, 0]
need(all(bad[bad[i]] != i for i in range(3)), "tie control")

# Every k-subset of the nested basis contains the needed witness.
for jmax in range(1, 6):
    for n in range(1, 2*jmax):
        for tags in combinations_with_replacement(range(jmax), n):
            if any(sum(t < j for t in tags) >= 2*j for j in range(1, jmax+1)):
                continue
            for k in range(2, n+1):
                for ordered in combinations(tags, k):
                    need(max(ordered) >= k//2, "nested witness")
                    count["witnesses"] += 1
            count["frames"] += 1
need(max([0, 0]) < 2//2, "control without the rank cap")

for m in (*range(2, 220), 10**10):
    epsilon = min(Q(1,10**9), Q(1,256*(m+1)))
    jmax = (33+4*m+16)//17
    need(Q(17*jmax,8)-4-Q(m,2)-2*epsilon*(m+1) >= Q(1,16), "independent site")
    need(Q(1,8)-2*epsilon*(m+1) >= Q(1,16), "collision")
    need((3-2*epsilon)+(1-2*epsilon) < 4 < (3-2*epsilon)*2, "marked edge")
    count["orders"] += 1
print("PASS " + " ".join(f"{k}={v}" for k, v in sorted(count.items())))
