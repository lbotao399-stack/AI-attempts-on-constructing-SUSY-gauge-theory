"""Exact ordered moments with arbitrary prefixes, repeated slots and singular kernels."""

from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, factorial
from random import Random


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL " + str(msg))


def reader(kernel):
    """Oriented complementary Pfaffians for an integer skew matrix."""
    all_ids = tuple(range(len(kernel)))

    @cache
    def pf(v):
        if not v:
            return 1
        return sum((-1)**(q-1) * kernel[v[0]][v[q]] * pf(v[1:q]+v[q+1:])
                   for q in range(1, len(v)))

    def read(w):
        if len(w) > len(kernel) or len(set(w)) < len(w):
            return 0
        flips = sum(i-q for q, i in enumerate(w))
        flips += sum(i > j for q, i in enumerate(w) for j in w[q+1:])
        return (-1)**flips * pf(tuple(i for i in all_ids if i not in w))

    return read


def sample(p, trial, rng):
    size = 2*p
    slots = list(range(size))
    rng.shuffle(slots)
    pairs = [(tuple(slots[q:q+2]), rng.choice((-1, 1))) for q in range(0, size, 2)]
    charge = [[0]*size for _ in slots]
    kernel = [[0]*size for _ in slots]
    for (i, j), sign in pairs:
        charge[i][j], charge[j][i] = sign, -sign
    for i in slots:
        for j in range(i):
            a = rng.randint(-3, 3) if trial and (trial != 1 or i < size-2) else 0
            kernel[i][j], kernel[j][i] = a, -a
    read = reader(kernel)
    if trial <= 1:
        require(read(()) == 0, "singular fixture")

    @cache
    def order(w):
        # The subtraction is done before the letters meet the external prefix.
        if not w:
            return (((), 1),)
        i, tail = w[0], w[1:]
        out = defaultdict(int)
        for v, a in order(tail):
            if i not in v:
                out[tuple(sorted((i,)+v))] += a * (-1)**sum(i > j for j in v)
        for q, j in enumerate(tail):
            mult = (-1)**(q+1) * charge[i][j]
            if mult:
                for v, a in order(tail[:q]+tail[q+1:]):
                    out[v] += mult*a
        return tuple(sorted((v, a) for v, a in out.items() if a))

    # Enumerate free words, including repetitions. Compare both orientations.
    for i, j, k in product(slots, repeat=3):
        require(order((i, i, k)) == (), "repeated first index")
        require(dict(order((i, j, k))) == {w: -a for w, a in order((i, k, j))},
                "adjacent swap")

    @cache
    def raw(t, k):
        if k == 0:
            return read(t)
        return sum(a*raw(t+w, k-1) for w, a in pairs)

    @cache
    def power(k):
        values = defaultdict(int)
        for selection in product(pairs, repeat=k):
            w, a = (), 1
            for v, b in selection:
                w, a = w+v, a*b
            for v, b in order(w):
                values[v] += a*b
        return tuple((w, a) for w, a in values.items() if a)

    def value(t, k):
        return sum(a*read(t+w) for w, a in power(k))

    require(not power(p+1), "saturation after contact")
    tests, mismatch = 0, 0
    prefixes = [(), tuple(slots), tuple(slots[:2])*2]
    prefixes += [tuple(rng.choice(slots) for _ in range(j)) for j in range(1, size+2)]
    for t in prefixes:
        for k in range(p+1):
            expected = sum((-1)**(k-j)*comb(p-j, k-j) * (factorial(k)//factorial(j))
                           * raw(t, j) for j in range(k+1))
            require(value(t, k) == expected, ("jet", t, k))
            rhs = sum(a*value(t+w, k) for w, a in pairs)
            rhs += (2*k-p)*value(t, k) + k*(p+1-k)*value(t, max(0, k-1))
            require(value(t, k+1) == rhs, ("contact recurrence", t, k))
            tests += 2
        separate = sum(a*b*read(t+w+v) for w, a in power(1) for v, b in power(1))
        mismatch += int(separate != value(t, 2))
    for m in range(-3, 5):
        for contact in (0, 1):
            other = [[(1-m*contact)*kernel[i][j] + m*charge[i][j]
                      for j in range(size)] for i in range(size)]
            numbers = [value((), j) if contact else raw((), j) for j in range(p+1)]
            require(all(a % factorial(j) == 0 for j, a in enumerate(numbers)), "integrality")
            require(reader(other)(()) == sum(m**j * (a//factorial(j))
                                             for j, a in enumerate(numbers)), "pencil")
            tests += 1
    return tests, mismatch


def run():
    rng = Random(134853)
    checks = [sample(p, i, rng) for p in range(1, 5) for i in range(6)]
    failures = sum(b for _, b in checks)
    require(failures > 0, "insensitive to ordering individual pairs separately")
    print("PASS", sum(a for a, _ in checks), "integer comparisons,",
          failures, "separate-order mismatches, 8 singular fixtures")


if __name__ == "__main__":
    run()
