"""Deterministic signed tick geometry and directed-cycle powers."""
from itertools import combinations_with_replacement, product
from random import Random


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def nearest(x, den):
    # One common nearest-integer tie rule for all occurrences.
    return (2*x+den)//(2*den)


def runs(y, x, ticks):
    prev = list(y)
    for k in range(1, ticks+1):
        target = [nearest((ticks-k)*a+k*b, ticks) for a, b in zip(y, x, strict=True)]
        for axis in range(4):
            point = tuple(prev)
            prev[axis] = target[axis]
            yield k, axis, point, tuple(prev)


def vertices(y, x, ticks):
    out = [y]
    for _, axis, u, v in runs(y, x, ticks):
        check(out[-1] == u, "join")
        step = 1 if v[axis] >= u[axis] else -1
        w = list(u)
        while w[axis] != v[axis]:
            w[axis] += step
            out.append(tuple(w))
    return out


def distance(x, y):
    return max(abs(a-b) for a, b in zip(x, y, strict=True))


def monotone(rng):
    count = 0
    for ticks in (1, 2, 5, 9, 18):
        for _ in range(120):
            y = tuple(rng.randrange(-15, 16) for _ in range(4))
            x = tuple(rng.randrange(-15, 16) for _ in range(4))
            points = vertices(y, x, ticks)
            check(points[-1] == x and len(points) == len(set(points)), "simple")
            check(len(points) == 1+sum(abs(a-b) for a, b in zip(y, x, strict=True)), "length")
            for _ in range(5):
                z = rng.choice(points)
                rad = rng.randrange(6)
                near = sum(distance(w, z) <= rad for w in points)
                check(near <= 8*rad+1, ("ball", points, z, rad))
                count += 1
    return count


def early(rng):
    count = 0
    for ticks in (17, 31, 64):
        for _ in range(100):
            y = tuple(rng.randint(-13, 27) for _ in range(4))
            x = tuple(a+rng.choice((-1, 1))*rng.randint(100*ticks, 600*ticks) for a in y)
            seen = [set() for _ in range(4)]
            for k, axis, u, v in runs(y, x, ticks):
                check(abs(v[axis]-u[axis]) >= 98, "long")
                line = u[:axis]+u[axis+1:]
                check(line not in seen[axis], "repeated line")
                seen[axis].add(line)
                for j in range(4):
                    if j == axis:
                        continue
                    l = k if j < axis else k-1
                    a = (ticks-l)*y[j]+l*x[j]
                    check(abs(ticks*u[j]-a)*2 <= ticks, "rounding")
                check(ticks*distance(v, y) <= k*distance(x, y)+ticks, "short initial part")
                count += 1
    return count


def strips():
    cases = 0
    # On each of three transverse coordinates exactly the affine
    # coefficient of the moving site controls the number of choices.
    for m in (9, 17, 24):
        for j in range(1, m+1):
            for a, b in product((-6, 0, 3), repeat=2):
                xs = [x for x in range(-60, 61) if nearest((m-j)*a+j*x, m) == b]
                check(len(xs) <= 1 + m//j, "one strip")
                if 4*j >= m:
                    check(len(xs) <= 5, "middle")
                cases += 1
            for k in range(m+1):
                if j == k:
                    continue
                xs = [x for x in range(-100, 101)
                      if nearest((m-j)*3+j*x, m) == nearest(-(m-k)*5+k*x, m)]
                check(len(xs) <= 1+2*m//abs(j-k), "different ticks")
                cases += 1
    return cases


def cycles():
    # Exponents in units of n^(1/4). A cycle of length >= 3
    # includes one full n for a possible cut, even if unused.
    cases = 0
    for size in range(3, 10):
        for sides in combinations_with_replacement(range(5), size):
            if sides[-1] != 4:
                continue
            for rays in range(1, sides.count(4)+1):
                cost = 4*sides[0]+4+rays-2*sum(sides)
                check(cost <= 0, ("cycle", sides, rays))
                cases += 1
    for free in range(2, 150):
        for rare in range(2):
            for double in range((free-rare)//2+1):
                check(2*free-2-double-rare >= 1, "net gain")
                cases += 1
    return cases


if __name__ == "__main__":
    rng = Random(429021)
    print(f"PASS {monotone(rng)} ball counts, {early(rng)} signed runs, "
          f"{strips()} strip counts, {cycles()} cycle and variation prices")
