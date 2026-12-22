"""Finite checks for the Wilson cylinder argument, by OpenAI Codex GPT-6.

These exact calculations test algebraic steps. They do not estimate a
limiting gap or evaluate the interacting Majorana integral.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

checks = Counter()
random = Random(2701222)


def verify(label, test):
    if not test:
        raise AssertionError((label, checks[label]))
    checks[label] += 1


def matrix(rows, cols, fn):
    return tuple(tuple(fn(i, j) for j in range(cols)) for i in range(rows))


def transpose(a):
    return tuple(zip(*a))


def matmul(a, *args):
    for b in args:
        a = tuple(
            tuple(sum(t * u for t, u in zip(row, col, strict=True)) for col in zip(*b))
            for row in a
        )
    return a


def diag(values):
    return matrix(len(values), len(values), lambda i, j: values[i] if i == j else 0)


def inv_diag(values):
    return diag([F(1, t) for t in values])


def randmat(h, w):
    return matrix(h, w, lambda i, j: random.randint(-3, 3))


def shear(n):
    # I+B and its inverse I-B with one nonzero off-diagonal.
    i = random.randrange(n)
    j = (i + random.randrange(1, n)) % n
    b = random.choice([-3, -2, 1, 2])

    def make(s):
        return matrix(n, n, lambda r, c: int(r == c) + s * b * int((r, c) == (i, j)))

    return make(1), make(-1)


def passages():
    for _ in range(65):
        n = random.randrange(2, 7)
        m = random.randrange(2, 7)
        r = random.randrange(1, n)
        a = randmat(m, n)
        vs = [random.randrange(1, 7) for _ in range(n)]
        vr = [random.randrange(1, 7) for _ in range(m)]
        xs, xi = shear(n)
        xr, yi = shear(m)
        p = diag([int(i < r) for i in range(n)])
        gs = matmul(transpose(xs), diag(vs))
        gr = matmul(transpose(xr), diag(vr))
        b = matmul(transpose(yi), a, transpose(xs))
        forward = matmul(inv_diag(vr), b, p, diag(vs))
        verify("passage", matmul(gr, forward) == matmul(a, gs, p))
        high = diag([int(i >= r) for i in range(n)])
        verify(
            "passage",
            matmul(transpose(xr), b, high, diag(vs))
            == matmul(transpose(xr), b, transpose(xi), gs, high),
        )
        backward = matmul(inv_diag(vr), a, p, diag(vs))
        moved = matmul(yi, backward, xs)
        verify("passage", matmul(transpose(gr), moved) == matmul(a, p, transpose(gs)))
        # Distinct inputs and outputs at the two halves and at the static maps.
        for k in range(1, 4):
            side = randmat(k, n)
            verify(
                "cut adjoint",
                transpose(matmul(side, high, transpose(gs)))
                == matmul(gs, high, transpose(side)),
            )


def cg(labels):
    slots = {0}
    for j in labels:
        slots = {k for v in slots for k in range(abs(j - v), j + v + 1, 2)}
    return slots


def slot_maps():
    # All edge parities of the open 2 by 2 by 2 box.
    edges = [(u, u ^ step) for u in range(8) for step in (1, 2, 4) if u < (u ^ step)]
    counts = Counter()
    witness = {}
    for values in product((0, 1), repeat=len(edges)):
        ends = [0] * 8
        for (u, v), b in zip(edges, values, strict=True):
            ends[u] ^= b
            ends[v] ^= b
        mask = tuple(ends)
        counts[mask] += 1
        witness[mask] = values
        verify("cut parity", sum(ends) % 2 == 0)
    for mask in product((0, 1), repeat=8):
        verify("cut parity", counts[mask] == (32 if sum(mask) % 2 == 0 else 0))
    for mask, values in witness.items():
        for _ in range(12):
            labels = [a + 2 * random.randrange(8) for a in mask]
            high = 2 * (2 + max(labels) // 2)
            for vertex in range(8):
                ends = [
                    high + b for e, b in zip(edges, values, strict=True) if vertex in e
                ]
                verify("static copy", labels[vertex] in cg(ends))


def act(word, state):
    # Apply a product of single-mode operators to an ordered occupation state.
    sign = 1
    for j, create in reversed(word):
        occupied = bool(state & (1 << j))
        if create == occupied:
            return 0, 0
        if (state & ((1 << j) - 1)).bit_count() % 2:
            sign = -sign
        state ^= 1 << j
    return sign, state


def fock():
    for n in range(1, 5):
        words = [
            [(k, False) for k in range(n) if a >> k & 1]
            + [(k, True) for k in range(n) if b >> k & 1]
            for a, b in product(range(1 << n), repeat=2)
        ]
        # Independence modulo 2 of the integer matrices implies independence over C.
        pivots = {}
        for word in words:
            line = 0
            for state in range(1 << n):
                c, v = act(word, state)
                if c:
                    line |= 1 << (v * (1 << n) + state)
                    verify(
                        "coherent parity",
                        (v.bit_count() - state.bit_count() - len(word)) % 2 == 0,
                    )
            while line:
                lead = line.bit_length() - 1
                if lead not in pivots:
                    pivots[lead] = line
                    break
                line ^= pivots[lead]
        verify("coherent basis", len(pivots) == 4**n)
    for _ in range(132):
        word = [(j, random.choice((True, False))) for j in random.sample(range(4), 3)]
        other = [
            (j, random.choice((True, False))) for j in random.sample(range(4, 8), 3)
        ]
        adj = [(j, not create) for j, create in reversed(other)]
        for state in range(256):
            a, u = act(word + adj, state)
            b, v = act(adj + word, state)
            verify("odd products", a == -b and u == v)


def qmul(left, right):
    # Q8 in SU(2), the imaginary units have square -1.
    sign = 1 if left * right > 0 else -1
    x, y = abs(left), abs(right)
    if min(x, y) == 1:
        return sign * x * y
    if x == y:
        return -sign
    return sign * (9 - x - y) * (1 if (y - x) % 3 == 1 else -1)


def qinv(x):
    return x if abs(x) == 1 else -x


def twist():
    # Directed transfer square with the possible flip on the far link.
    # Evaluate the noncommuting plaquette in each orientation independently.
    used = False
    for sizes in ((3, 4, 3, 3), (4, 7, 2, 3), (5, 6, 3, 2)):
        grid = list(product(*(range(n) for n in sizes)))
        links = {
            (u, d): random.choice((-4, -3, -2, -1, 1, 2, 3, 4))
            for u in grid
            for d in range(4)
        }

        def step(site, d):
            return tuple((a + (d == i)) % sizes[i] for i, a in enumerate(site))

        def square(site, axis, across, cut, flips):
            a = links[(site, axis)]
            b = links[(step(site, axis), across)]
            c = links[(step(site, across), axis)]
            d = links[(site, across)]
            far = (step(site, axis), across)
            if site[axis] == cut and far in flips:
                b = -b
            return qmul(qmul(a, b), qinv(qmul(d, c)))

        for t, x in product(range(sizes[0]), range(sizes[1])):
            hits = 0
            c0 = {(u, 0) for u in grid if u[0] == t}
            c1 = {(u, 1) for u in grid if u[1] == x}
            for site in grid:
                for i in range(4):
                    for j in range(i + 1, 4):
                        ref = square(site, i, j, 0, set())
                        time = square(site, i, j, t, c1) if i == 0 else ref
                        if j == 1:
                            space = qinv(square(site, j, i, x, c0))
                        elif i == 1:
                            space = square(site, i, j, x, c0)
                        else:
                            space = ref
                        verify("temporal center", space == time)
                        hits += time != ref
                        used |= time == -ref and abs(ref) > 1
            verify("temporal center", hits == prod(sizes[2:]))
    verify("temporal center", used)
    # Include spectra with matched odd and even maxima and positive supertrace.
    for k in range(2, 7):
        for extra in range(1, 6):
            for length in range(4, 20):
                even = (1 + extra) * k**length
                odd = k**length
                verify(
                    "need odd test",
                    even > odd and F(even - odd, even + odd) == F(extra, extra + 2),
                )
                low = (k - 1) ** length
                verify(
                    "odd trace",
                    F(2 * low, even + low)
                    <= 2 * F((extra + 1) * k + k - 1, k) * F(k - 1, k) ** (length - 1),
                )


def separated():
    # Fiber and gauge dimensions differ. Keep a nonconstant positive kernel.
    for _ in range(40):
        dim = 4
        sites = random.randrange(2, 7)
        kernel = [[(3 if i == j else 1) for j in range(sites)] for i in range(sites)]
        left = [diag([1 + i, 2 + i, 4, 3]) for i in range(sites)]
        right = [inv_diag([1 + i, 2 + i, 4, 3]) for i in range(sites)]
        u = [[random.randint(-3, 3), 0, 0, random.randint(-3, 3)] for _ in range(sites)]
        v = [[0, random.randint(-3, 3), random.randint(-3, 3), 0] for _ in range(sites)]
        vacuum = ((1, 0, 0, 0),)
        for i, j in product(range(sites), repeat=2):
            a = matmul(transpose((u[i],)), vacuum, right[i])
            b = matmul(right[j], transpose(vacuum), (v[j],))
            raw = matmul(a, left[i], diag([kernel[i][j]] * dim), left[j], b)
            result = matrix(dim, dim, lambda r, c: F(raw[r][c], kernel[i][j]))
            verify("rank one", result == matmul(transpose((u[i],)), (v[j],)))
            verify(
                "rank one",
                all(
                    result[r][c] == 0
                    for r, c in product(range(dim), repeat=2)
                    if (r.bit_count() + c.bit_count()) % 2 == 0
                ),
            )


def rectangle():
    for length in range(8, 35):
        for _ in range(25):
            counts = [random.randrange(6) for _ in range(length)]
            fixed = []
            double = 0
            for j in range(length):
                double += counts[j] + counts[(j + 1) % length]
                fixed.append(
                    counts[(j + (length + 1) // 2) % length] if length % 2 else 0
                )
            verify(
                "reflection",
                double == 2 * sum(counts) and sum(fixed) == length % 2 * sum(counts),
            )
            verify("reflection", min(fixed) * length <= sum(counts))
    for _ in range(700):
        n = random.randrange(2, 22)
        d = n * random.randrange(1, 45)
        point = [random.randrange(n), random.randrange(n), random.randrange(d)]
        image = [random.randrange(-4, 5) for _ in point]
        for j, s in enumerate((n, n, d)):
            u = (point[j] + s // 2) % s - s // 2
            verify("grid lift", abs(u + image[j] * s) >= abs(u))
        time, long, short = [random.randrange(2501) for _ in range(3)]
        total = random.randrange(time + long + short, 14 * (time + long + short) + 1)
        verify("three estimates", 3 * time + 4 * long + short >= F(total, 14))
        b = 3 ** random.randrange(1, 7)
        # The six forced sites give the scaled price at each p including b<beta^4.
        beta = F(random.randrange(1, b + 1))
        t = F(random.randrange(1, 13), 13)
        for p in range(6, 13):
            raw = (
                beta ** (4 * p)
                * (F(b) / beta) ** (2 * (p - 6))
                * (t / (beta**2 * b**2)) ** p
            )
            verify(
                "six marked sites",
                raw == (beta / b) ** 12 * t**p and raw <= (beta / b) ** 12 * t**6,
            )
        tags = [random.randrange(1, 7) for _ in range(5)]
        a = F(1, 36 * 3 ** random.randrange(1, 8))
        scale = a * b
        verify(
            "physical dilation",
            scale**5 * sum(tags) ** 2 / b == a * scale**4 * sum(tags) ** 2,
        )


passages()
slot_maps()
fock()
twist()
separated()
rectangle()
print(dict(sorted(checks.items())))
print("PASS", sum(checks.values()))
