"""Exact tests of common offsets, ordered losses and exterior sampling."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def need(value, case):
    if not value:
        raise ValueError(case)


tested = Counter()
rng = Random(641101)
for m in (2, 3, 4, 7, 11, 30):
    k = 64 * m
    # Integer coordinates in a box of length 5k. The margin is
    # strict at distance 5. The formula includes periodic wrapping.
    side = 5*k
    failed = []
    for x in range(side):
        candidates = [(x//5 + j) % k for j in (-1, 0, 1, 2)]
        lost = {j for j in candidates if min((x-5*j) % side, (5*j-x) % side) < 5}
        need(len(lost) == 1 + int(x % 5 != 0), ("margin", m, x))
        if m <= 4:
            need(lost == {j for j in range(k) if (x-5*j) % side < 5 or
                         (x-5*j) % side > side-5}, ("wrap", m, x))
        failed.append(lost)
        tested["offsets"] += 1
    for _ in range(26):
        mass = [0]*k
        total = 0
        for _ in range(51):
            loss = set()
            for _ in range(4*m):
                loss.update(failed[rng.randrange(side)])
            need(len(loss) <= 8*m, "too many offsets")
            amount = rng.getrandbits(91)
            total += amount
            for j in loss:
                mass[j] += amount
            tested["lists"] += 1
        need(8*sum(mass) <= k*total and 8*min(mass) <= total, "common choice")
    delta = Q(1,64*m*m)
    need(1-Q(1,8)-m*(m-1)*delta >= Q(55,64), "recovery")
    # Iterate the exterior move with arbitrary nonnegative savings.
    for _ in range(50):
        j2 = rng.randint(16, 10**5)
        gamma = Q(rng.randint(2, 10**6), 2)
        p = m * gamma**2 * j2
        top = rng.randint(1, 10**6)
        b = top
        for j in range(1, m):
            b = (top + p*b) * Q(rng.randint(1, 128), 128)
            need(b <= (1+p)**j * top, "exterior recurrence")
            tested["moves"] += 1

# Disjoint spatial sites far enough that a test ball sees at
# most one. Each entry is squared mass of one quaternion line,
# in a separate color. Therefore all restrictions are diagonal.
m = 3
delta = Q(1,64*m*m)
alpha = delta / 2
shared = [(1, alpha), (0, 1-alpha)]
n = 2*m+4
spread = [(1, Q(63,64))] + [(0, Q(1,64*n))] * n
locked = [(1, 1)]
for data, small, exterior in [(shared, True, False), (spread, False, True),
                              (locked, False, False)]:
    need(all(sum(row[i] for row in data) == 1 for i in range(2)), data)
    need(all(min(row) <= delta for row in data) == small, "second line")
    passes = True
    for length in range(1, min(len(data), m+1)+1):
        for union in combinations(range(len(data)), length):
            outside = [1-sum(data[j][i] for j in union) for i in range(2)]
            for j in union:
                # One line can be removed. The remaining diagonal
                # must be bounded with squared cost 256.
                passes &= any(data[j][i] <= 256*outside[i] for i in range(2))
                tested["exterior"] += 1
    need(passes == exterior, "exterior example")

# Independent localized lines, one per cell. All alternating
# lists with distinct complex coordinates survive the pair rule.
for cells in range(1, 5):
    for length in range(2, min(5,2*cells)+1):
        for slots in product(range(2*cells), repeat=length):
            if len(set(slots)) != length:
                continue
            occupancy = Counter(i//2 for i in slots)
            need(max(occupancy.values()) <= 2, "overflow")
            tested["complete"] += 1
            tested["omitted_by_distinct_sites"] += int(max(occupancy.values()) == 2)
need(tested["omitted_by_distinct_sites"] > 100, "missing double visits")
print("PASS " + " ".join(f"{k}={v}" for k, v in sorted(tested.items())))
