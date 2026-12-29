"""Exact independent endpoint sums, coarsening and high values.

Integers are used to force collisions, signs, height ties and cancellations.
The atoms are just test arrays for the deterministic multilinear argument.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod
from random import Random

rng = Random(730519)
counts = Counter()


def check(label, ok):
    if not ok:
        raise ArithmeticError((label, counts[label]))
    counts[label] += 1


@cache
def pairings(indices):
    if not indices:
        return [(1, ())]
    answer = []
    for j in range(1, len(indices)):
        for phase, rest in pairings(indices[1:j] + indices[j+1:]):
            answer.append(((-1)**(j+1)*phase, ((indices[0], indices[j]),) + rest))
    return answer


def direct_pf(entries, indices):
    if not indices:
        return 1
    return sum((-1)**(j+1) * entries[indices[0], indices[j]]
               * direct_pf(entries, indices[1:j] + indices[j+1:])
               for j in range(1, len(indices)))


def assignments(x, indices, h):
    table = defaultdict(int)
    for phase, edges in pairings(indices):
        for c in product(h, repeat=len(edges)):
            key = [-1]*len(indices)
            value = phase
            for (i, j), b in zip(edges, c):
                key[i] = key[j] = b
                value *= x[i, j][b]
            table[tuple(key)] += value
            counts["paired assignments"] += 1
    return dict(table)


def pf_by_slot(x, ids, key):
    entries = {(i, j): x[i, j][key[i]] if key[i] == key[j] else 0 for i, j in x}
    return direct_pf(entries, ids)


def sum_pf(x, indices, subset):
    return direct_pf({pair: sum(vals[b] for b in subset) for pair, vals in x.items()}, indices)


def difference(x, y, indices):
    b = max(sum(abs(a)+abs(d) for a, d in zip(x[e], y[e])) for e in x)
    price, uniform = 0, 0
    for _, edges in pairings(indices):
        for e in edges:
            changed = sum(abs(a-d) for a, d in zip(x[e], y[e]))
            price += changed * prod(sum(abs(a)+abs(d) for a, d in zip(x[j], y[j]))
                                    for j in edges if j != e)
            uniform += changed * b**(len(edges)-1)
    check("uniform budget", price <= uniform)
    return price


def high_terms(x, ids, cut, h):
    # Coefficient with a prescribed set of high factors. All remaining
    # slots are uncut. The sign is the permutation bringing those pairs first.
    def rec(available, r):
        if not r:
            return [sum_pf(x, available, h)]
        if len(available) < 2*r:
            return []
        out = []
        for i in range(len(available)):
            for j in range(i+1, len(available)):
                a, b = available[i], available[j]
                val = sum(x[a, b][k] for k in h if k >= cut)
                sub = available[:i] + available[i+1:j] + available[j+1:]
                for z in rec(sub, r-1):
                    out.append((-1)**(i+j-1) * val * z)
        return out

    factorial, total = 1, 0
    for r in range(len(ids)//2+1):
        factorial *= max(1, r)
        marks = rec(ids, r)
        check("order divisor", sum(marks) % factorial == 0)
        total += (-1)**r * (sum(marks) // factorial)
    return total


def trial(n, heights, number):
    ids = tuple(range(n))
    h = tuple(range(heights))
    x = {(i, j): [rng.randrange(-3, 4) for _ in h] for i in ids for j in ids if i < j}
    y = {e: [t + rng.choice((0, 0, 1, -1)) if (number in e or number == n) else t
             for t in row] for e, row in x.items()}
    table, other = assignments(x, ids, h), assignments(y, ids, h)
    check("all heights", sum(table.values()) == sum_pf(x, ids, h))
    check("same domain", set(table) == set(other))
    for _ in range(20):
        key = tuple(rng.choice(h) for _ in ids)
        check("endpoint formula", table.get(key, 0) == pf_by_slot(x, ids, key))
    tv = sum(abs(value-other[key]) for key, value in table.items())
    check("pointwise telescoping", tv <= difference(x, y, ids))
    grouped = defaultdict(int)
    masked = 0
    for key, value in table.items():
        # A genuine joint partition, not separately specified by the endpoints.
        cell = (sum((i+1)*k for i, k in enumerate(key)) + rng.randrange(4)) % 7
        grouped[cell] += value-other[key]
        masked += rng.choice((-1, 0, 1)) * (value-other[key])
    check("coarsening", sum(map(abs, grouped.values())) <= tv)
    check("joint mask", abs(masked) <= tv)
    counts["strict cancellation"] += int(abs(sum(grouped.values())) < tv)
    for b in range(heights+1):
        low = sum(v for key, v in table.items() if max(key) < b)
        check("low exact", low == sum_pf(x, ids, h[:b]))
        if n <= 8:
            check("high subtraction", low == high_terms(x, ids, b, h))


if __name__ == "__main__":
    for n, h, r in [(2, 5, 9), (4, 4, 13), (6, 5, 10), (8, 3, 5), (10, 2, 2)]:
        for k in range(r):
            trial(n, h, k % (n+1))
    check("nontrivial cases", counts["strict cancellation"] > 20)
    print("PASS", dict(counts))
