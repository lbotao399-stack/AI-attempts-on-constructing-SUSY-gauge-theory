"""Exact quaternion minors of full positive sources and whole-height split tests."""
from itertools import combinations, product
from math import prod
from random import Random


ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
RNG = Random(20261229)


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def quaternion():
    return tuple(RNG.randint(-2, 2) for _ in range(4))


def scale(a, x):
    return tuple(a * t for t in x)


def norm(x):
    return sum(a * a for a in x)


def adj(x):
    a, b, c, d = x
    return a, -b, -c, -d


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def cmul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def determinant(qmatrix):
    """Complex representation, Gaussian integer fraction-free elimination."""
    arr = []
    for row in qmatrix:
        top, bottom = [], []
        for a, b, c, d in row:
            top.extend(((a, b), (c, d)))
            bottom.extend(((-c, d), (a, -b)))
        arr.extend((top, bottom))
    n = len(arr)
    check(all(len(row) == n for row in arr), qmatrix)
    sign = 1
    prev = (1, 0)
    for j in range(n-1):
        pivot = next((r for r in range(j, n) if arr[r][j] != (0, 0)), None)
        if pivot is None:
            return 0
        if pivot != j:
            arr[pivot], arr[j] = arr[j], arr[pivot]
            sign *= -1
        u, v = prev
        z = u*u+v*v
        for r in range(j+1, n):
            for s in range(j+1, n):
                p, q = cmul(arr[j][j], arr[r][s])
                a, b = cmul(arr[r][j], arr[j][s])
                c, d = cmul((p-a, q-b), (u, -v))
                check(c % z == d % z == 0, "nonexact division")
                arr[r][s] = (c//z, d//z)
        prev = arr[j][j]
    a, b = arr[-1][-1]
    check(b == 0 and sign*a >= 0, (qmatrix, sign, a, b))
    return sign*a


def full(rows, weights, kernel):
    """Positive mixed block with the two compulsory kernel tops bordered in.

    Rows on either sign can have projections on *all* positive lines,
    including lines outside the selected subset.
    """
    p, m = rows
    a, b = kernel
    n = len(weights)
    mixed = []
    for x in p:
        row = []
        for y in m:
            terms = (scale(s, mul(x[i], adj(y[i]))) for i, s in enumerate(weights))
            row.append(tuple(map(sum, zip(*terms))))
        mixed.append(row + x[n:])
    for j in range(b):
        mixed.append([adj(y[n+j]) for y in m] + [ZERO]*a)
    return determinant(mixed)


def omissions():
    counts = dict(crossed=0, mixed=0, kernel=0, tied=0, extra=0)
    # sign 0 and sign 1 have common positive indices and separate zero lists.
    for k, used in ((0, 2), (0, 3), (2, 1), (2, 2), (4, 0), (4, 1), (6, 0)):
        for kp in range(k+1):
            kernel = (kp, k-kp)
            for tied in (False, True):
                n = used+2
                weights = [3 if tied else 1+2*i for i in range(n)]
                price = prod(w*w for w in weights[:used])
                lines = [(s, i) for s in range(2) for i in
                         (*range(used), *range(n, n+kernel[s]))]
                def basis(s, i):
                    return [ONE if j == i else ZERO for j in range(n+kernel[s])]
                def native(rest):
                    return [[basis(s, i) for t, i in rest if s == t] for s in range(2)]
                check(full(native(lines), weights, kernel) == price, (lines, weights))
                for x, y in combinations(lines, 2):
                    s, g = x
                    t, h = y
                    if g < n and h < n and (s == t or g == h):
                        continue
                    rest = [z for z in lines if z not in (x, y)]
                    for _ in range(3):
                        u = [quaternion() for _ in range(n+kernel[s])]
                        v = [quaternion() for _ in range(n+kernel[t])]
                        rows = native(rest)
                        rows[s].append(u)
                        rows[t].append(v)
                        value = full(rows, weights, kernel)
                        direct = price*norm(u[g])*norm(v[h])
                        if s == t:
                            minor = determinant([[u[g], u[h]], [v[g], v[h]]])
                            check(value == price*minor, (kernel, weights, x, y, value, minor))
                            reverse = price*norm(u[h])*norm(v[g])
                            check(direct <= 2*value+2*reverse, (value, reverse))
                            if g >= n and h >= n:
                                # Two site rows diagonalize the weighted compression as
                                # a sum. Their individual mixed entries need not vanish.
                                rows[s][-2] = u[:h]+[scale(-1, u[h])]+u[h+1:]
                                other = full(rows, weights, kernel)
                                check(value+other == 2*(direct+reverse), (x, y))
                        else:
                            check(value == direct, (kernel, weights, x, y, value, direct))
                        counts[("crossed", "mixed", "kernel")[(g >= n)+(h >= n)]] += 1
                        counts["tied"] += int(tied and used > 1)
                        counts["extra"] += int(any(norm(i) for i in u[used:n]+v[used:n]))
    # A mate is not a permissible second hole. Spectator directions can cancel.
    row1 = [ONE, ONE, ZERO]
    row2 = [ONE, scale(-1, ONE), ZERO]
    e2 = [ZERO, ZERO, ONE]
    check(full([[e2, row1], [e2, row2]], [1, 1, 1], (0, 0)) == 0
          and norm(row1[0])*norm(row2[0]) == 1, "mate control")
    # Same-sign kernel/positive holes cannot be charged by the direct product alone.
    trap = [ONE, ONE, ZERO]
    check(full([[trap, trap, [ZERO, ZERO, ONE]], [[ONE]]], [1], (2, 0)) == 0
          and norm(trap[0])*norm(trap[1]) == 1, "reverse control")
    return counts


def partitions(total, bound):
    if total == 0:
        yield ()
    for v in range(1, min(total, bound)+1):
        for tail in partitions(total-v, v):
            yield (v, *tail)


def splits():
    count = assignments = examples = 0
    for n in range(3, 13):
        for k in range(0, n+1, 2):
            for m in partitions(n-k, n-k):
                possible = []
                for u in product(*(sorted({c//2, (c+1)//2}) for c in m)):
                    v = tuple(c-r for c, r in zip(m, u))
                    du, dv = k+2*sum(u), k+2*sum(v)
                    if du != 2*((n+1)//2):
                        continue
                    count += 1
                    check(dv == 2*(n//2) and du+dv == 2*n, (n, k, m, u))
                    for c, a, b in zip(m, u, v):
                        check(max(a, b) <= (c+1)//2, "minimal line capacity")
                        check((a >= 2)+(b >= 2) <= max(c-2, 0), "tail exponent")
                    for d, side in ((du, u), (dv, v)):
                        check(2*((d-1)//2) == d-2, "physical price")
                        if d == 2:
                            continue
                        check(k == 0 or k >= 2, k)
                        check(sum(side) > 1 or k > 0, "helper")
                        for i, a in enumerate(side):
                            if a:
                                check(a >= 2 or sum(side) > a or k >= 2, "second line")
                    possible.append((du, dv, u, v))
                check(possible, "missing balanced split")
                assignments += 1
                if n > 4:
                    continue
                for marks in product(range(n-1), repeat=len(m)+int(k > 0)):
                    zero = marks[-1] if k else 0
                    def level(d, q):
                        if d == 2:
                            return 0
                        return max([zero]+[marks[i] for i, a in enumerate(q) if a])
                    best = max(level(du, u)+level(dv, v) for du, dv, u, v in possible)
                    sufficient = (max(marks) >= n-2 or
                                  (n == 4 and (zero > 0 or
                                   sum(a for a, b in zip(m, marks) if b) >= 2)))
                    check((best >= n-2) == sufficient, (n, k, m, marks, best))
                    examples += 1
    return count, assignments, examples


def recover():
    """Count collisions of the surviving lists, including large ties."""
    recovered = {}
    count = 0
    for capacities in ((1, 2, 3), (4, 4), (1, 1, 1, 1, 1), (6,)):
        indices = [(c, j) for c, cap in enumerate(capacities) for j in range(cap)]
        for k in (0, 2, 4):
            zeros = [(2, 0, z) for z in range(k)]
            for u in product(*(range(d+1) for d in capacities)):
                if k+2*sum(u) < 4:
                    continue
                candidates = [(s, c, j) for c, j in indices if u[c] for s in (0, 1)]
                for a, b in combinations(candidates+zeros, 2):
                    if a[0] < 2 and b[0] < 2:
                        if a[0] == b[0] or a[1:] == b[1:]:
                            continue
                    holes = {a, b}
                    included = {(c, j) for s, c, j in holes if s < 2}
                    if any(sum(c == t for c, _ in included) > i for t, i in enumerate(u)):
                        continue
                    for c, j in indices:
                        if sum(c == t for t, _ in included) < u[c]:
                            included.add((c, j))
                    exact = set(zeros) | {(s, c, j) for c, j in included for s in (0, 1)}
                    rest = frozenset(exact-holes)
                    key = capacities, k, rest
                    check(key not in recovered, (key, holes, recovered.get(key)))
                    recovered[key] = (u, holes)
                    count += 1
    return count


if __name__ == "__main__":
    print("PASS", omissions(), "splits/occupancies/marks", splits(), "recovered", recover())
