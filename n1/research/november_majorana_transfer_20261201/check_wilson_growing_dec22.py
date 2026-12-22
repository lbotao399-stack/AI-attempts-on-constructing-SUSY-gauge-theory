"""Finite identities for the signed Wilson growing-tree estimates.

Only exact finite algebra and rational powers are checked.
The uniform estimates in the accompanying notes require their analytic proofs.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from random import Random


checks = Counter()


def require(name, condition):
    if not condition:
        raise AssertionError(name)
    checks[name] += 1


# Hurwitz units and their tangent vectors, stored as twice each quaternion.
one = (2, 0, 0, 0)
units = list(product((-1, 1), repeat=4)) + [
    tuple(sign * 2 * (i == j) for i in range(4))
    for j in range(4) for sign in (-1, 1)
]
imag = [tuple(2 * (i == j) for i in range(4)) for j in range(1, 4)]


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    w = (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
         a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    if any(z % 2 for z in w):
        raise ArithmeticError("nonintegral doubled coordinate")
    return tuple(z // 2 for z in w)


def inv(x):
    return x[0], -x[1], -x[2], -x[3]


def adj(x, y):
    return mul(mul(x, y), inv(x))


def fold(qs):
    v = one
    for q in qs:
        v = mul(v, q)
    return v


def step(x, direction):
    k = abs(direction)-1
    return tuple(z + ((direction > 0) - (direction < 0)) * (i == k)
                 for i, z in enumerate(x))


def link(x, direction):
    if direction < 0:
        return inv(link(step(x, direction), -direction))
    n = 5 * direction + x[0]*x[1] + x[2]*direction
    n += sum((2*i + 7)*v for i, v in enumerate(x))
    return units[n % len(units)]


def path(x, word):
    q = one
    for d in word:
        q = mul(q, link(x, d))
        x = step(x, d)
    return x, q


def face(x, i, j):
    return path(x, [i, j, -i, -j])[1]


def rotations_and_cubes():
    for u in units:
        require("inverse", mul(u, inv(u)) == one)
        first = [mul(t, u)[0] for t in imag]
        second = [mul(t, mul(t, u))[0] for t in imag]
        require("radial first", first == [-i for i in u[1:]])
        require("radial second", sum(second) == -3*u[0])
        for beta in (4, 7, 31):
            require("kernel Laplacian", beta*sum(second)*2 + beta**2*sum(t*t for t in first)
                    == -6*beta*u[0] + beta**2*(4-u[0]**2))
    for x in product(range(2), repeat=4):
        for i, j, k in permutations(range(1, 5), 3):
            def carried(a, b, c):
                return adj(link(x, a), face(step(x, a), b, c))
            left = fold([face(x, i, j), carried(j, i, k), face(x, j, k)])
            right = fold([carried(i, j, k), face(x, i, k), carried(k, i, j)])
            require("cube", left == right)
        for i, j in combinations(range(1, 5), 2):
            v, links = x, []
            for d in (i, j, -i, -j):
                links.append(link(v, d))
                v = step(v, d)
            u = fold(links)
            for edge in range(4):
                prefix = fold(links[:edge + (edge >= 2)])
                for t in imag:
                    values = links.copy()
                    if edge < 2:
                        values[edge] = mul(t, links[edge])
                    else:
                        values[edge] = tuple(-q for q in mul(links[edge], t))
                    direction = adj(prefix, t)
                    if edge >= 2:
                        direction = tuple(-q for q in direction)
                    derivative = fold(values)
                    require("full drift", derivative == mul(direction, u))
                    require("energy drift", -2*derivative[0]
                            == sum(a*b for a, b in zip(direction[1:], u[1:])))


def digit_word(x, levels):
    return [i + 1 for k in reversed(range(levels)) for i in range(4)
            for _ in range(((x[i] // (3**k)) % 3) * 3**k)]


def heights(t, word):
    result = [t]
    for d in word:
        result.append(result[-1] + (d == 1) - (d == -1))
    return result


def lift(t, word, site, verify):
    old = path(site, word)[1] if verify else None
    changes = 0
    while True:
        levels = heights(t, word)
        lo = min(levels)
        if lo == t:
            break
        i = levels.index(lo)
        j = len(levels) - 1 - levels[::-1].index(lo)
        require("lowest plateau", all(h == lo for h in levels[i:j+1])
                and word[i-1] == -1 and word[j] == 1)
        plateau = word[i:j]
        for k, axis in enumerate(plateau):
            a = word[:i-1] + plateau[:k] + [-1]
            b = plateau[k+1:] + word[j:]
            previous = a + [axis] + b
            moved = a + [1, axis, -1] + b
            reduced = word[:i-1] + plateau[:k+1] + [-1] + b
            before = heights(t, previous)
            crossings = Counter(min(s, e) for s, e in zip(before, before[1:]) if s != e)
            require("slot cap", max(crossings.values()) <= 2)
            if verify:
                start, q = path(site, a)
                short = link(start, axis)
                replacement = path(start, [1, axis, -1])[1]
                loop = face(start, axis, 1)
                require("one temporal error", mul(short, inv(replacement)) == loop)
                original = path(site, previous)[1]
                shifted = path(site, moved)[1]
                require("bracket cancellation", path(site, reduced)[1] == shifted)
                require("ordered lift", mul(adj(q, loop), shifted) == original)
                require("telescope", original == old)
                old = shifted
            changes += 1
        word = word[:i-1] + plateau + word[j+1:]
        if verify:
            require("completed lift", old == path(site, word)[1])
    require("lifted path", all(abs(d) != 1 for d in word))
    return changes


def digit_trees():
    rng = Random(270)
    origin = (0,)*4
    for levels in (1, 2, 3, 4):
        B = 3**levels
        for trial in range(32):
            u, v = sorted((tuple(rng.randrange(B) for _ in range(4))
                           for _ in range(2)), reverse=True)
            if trial == 0:
                u, v = (B-1,)*4, (B-1, 0, B-1, 0)
            wu, wv = digit_word(u, levels), digit_word(v, levels)
            require("digit endpoint", path(origin, wu)[0] == u and path(origin, wv)[0] == v)
            cut = heights(0, wu).index(v[0])
            exc = [-i for i in reversed(wv)] + wu[:cut]
            require("level endpoint", heights(v[0], exc)[-1] == v[0])
            changes = lift(v[0], exc, v, levels <= 2 and trial < 12)
            require("area count", changes <= 8*B*B)
            h = 3**(levels-1)
            w = tuple(i % h for i in u)
            require("nested zero digits", digit_word(w, levels) == digit_word(w, levels-1))
            prefix = tuple(i-i % h for i in u)
            require("prefix cancellation", wu == digit_word(prefix, levels) + digit_word(w, levels-1))


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def kron(a, b):
    return tuple(tuple(x*y for x in r for y in s) for r in a for s in b)


def scale(k, a):
    return tuple(tuple(k*x for x in row) for row in a)


def star(a):
    return tuple(tuple(x.conjugate() for x in row) for row in zip(*a))


def add(a, b):
    return tuple(tuple(u+v for u, v in zip(r, s)) for r, s in zip(a, b))


def reflection_and_hodge():
    # These Gaussian integers and all intermediate sums are exactly representable.
    x = ((0, 1), (1, 0))
    y = ((0, -1j), (1j, 0))
    z = ((1, 0), (0, -1))
    unit = ((1, 0), (0, 1))
    eye = kron(unit, unit)
    gamma = (kron(x, unit), kron(y, x), kron(y, y), kron(y, z))
    charge = multiply(gamma[0], gamma[2])
    fifth = multiply(multiply(gamma[0], gamma[1]), multiply(gamma[2], gamma[3]))
    for i in range(1, 4):
        spin = scale(1j, multiply(fifth, gamma[i]))
        require("spin square", multiply(spin, spin) == eye)
        require("charge preserved",
                multiply(multiply(tuple(zip(*spin)), charge), spin) == charge)
        for j, g in enumerate(gamma):
            require("axis reversal", multiply(multiply(spin, g), spin)
                    == scale(-1 if i == j else 1, g))

    def exterior(d, r):
        from_slots = list(combinations(range(4), r))
        matrix = []
        for slots in combinations(range(4), r+1):
            row = [0]*len(from_slots)
            for k, axis in enumerate(slots):
                row[from_slots.index(slots[:k]+slots[k+1:])] = (-1)**k*d[axis]
            matrix.append(row)
        return tuple(tuple(row) for row in matrix)

    for d in product((0, 1j-1, -2, -1j-1), repeat=4):
        lap = sum(v*v.conjugate() for v in d)
        d1, d2 = exterior(d, 1), exterior(d, 2)
        curl = multiply(d1, star(d1))
        alt = multiply(star(d2), d2)
        require("Hodge", add(curl, alt) ==
                tuple(tuple(lap*(i == j) for i in range(6)) for j in range(6)))
        require("projection", multiply(curl, curl) == scale(lap, curl))
        require("incidence", multiply(star(d1), curl) == scale(lap, star(d1)))
        require("closed curl", not any(any(row) for row in multiply(d2, curl)))
        require("rank", sum(curl[i][i] for i in range(6)) == 3*lap)


def walk_and_weights():
    for distance in range(1, 18):
        law = Counter({distance: 1})
        for n in range(33):
            reflected = sum(comb(2*n, j+n) for j in range(1-distance, distance+1)
                            if -n <= j <= n)
            require("killed lazy mass", sum(law.values()) == reflected)
            require("walk central", reflected <= 2*distance*comb(2*n, n))
            nxt = Counter()
            for i, value in law.items():
                for j, factor in ((i-1, 1), (i, 2), (i+1, 1)):
                    if j > 0:
                        nxt[j] += factor * value
            law = nxt
    for B in (1, 3, 9, 27):
        for h in (1, B):
            counts = Counter(i-j for i in range(h) for j in range(B))
            require("cell norm", sum(counts.values())**4 == h**4*B**4)
            require("mixed contact", counts[0]**4 == min(B, h)**4)
            if h == B:
                for d in range(-B, B+1):
                    require("overlap", counts[d] == B-abs(d))
        for count in range(1, 6):
            for powers in product((0, 1, 2), repeat=count):
                require("one-bond shift price", sum((2*d+1)*d for d in powers)
                        <= 3*(1+sum(powers))**2)
        for k in range(1, 21):
            for value in (Q(1), Q(3, 2), Q(1001, 1000)):
                require("shell absorption", 1+k*(value-1) <= value**k)


def holder_and_powers():
    for N in (36, 324, 996, 1001):
        for s in range(1, 8):
            for h in range(N-2*s+1):
                z = Q(h, N-2*s)
                use = (1-z)/2+z*Q(s, N)
                require("two-end Holder", 2*use+Q(h, N) == 1)
                require("neutral power", (1-z)*Q(N-2*s, 2*N) == Q(N-2*s-h, 2*N))
                if 2*h <= N-2*s:
                    z = Q(2*h, N-2*s)
                    require("column Holder", (1-z)/2 + z*Q(s, N)+Q(h, N) == Q(1, 2))
                    require("padded thermal", (1-z)*Q(N-2*s, 2*N)
                            == Q(N-2*s-2*h, 2*N))
    for k, p, n in product(range(6), range(0, 8, 2), range(9)):
        labels = 2*k+p+n
        for pieces in range(labels//2+1):
            power = 4*k+Q(5*p, 2)+2*n-4*pieces
            require("source powers", power == Q(p, 2)+2*(labels-2*pieces))
            require("pair gate", (power == 0) == (p == 0 and 2*pieces == labels))
    for q in range(1, 501):
        alpha = Q(1, 1280000*q)
        require("offset powers", 8*q+2*(q-1) <= 10*q)
        require("fixed order boundary", 10*q*alpha == Q(3, 16*24000))
        require("excursion powers", (10*q+3)*alpha < Q(1, 48000))
    require("sharp pair boundary", Q(7, 168000) == Q(1, 24000))
    require("column decay", Q(1, 4)*3/4 == Q(3, 16))
    require("spectator growth", (1-Q(1, 4))/2 == Q(3, 8))
    require("low band", Q(1, 2)-Q(2, 100) > Q(2, 5))


if __name__ == "__main__":
    rotations_and_cubes()
    digit_trees()
    reflection_and_hodge()
    walk_and_weights()
    holder_and_powers()
    for name, count in sorted(checks.items()):
        print(f"{name}: {count}")
    print("PASS", sum(checks.values()), "finite checks in", len(checks), "groups")
