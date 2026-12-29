"""Finite checks for the directed count, mixed weights and inverse placements."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, prod


stats = Counter()


def require(name, value):
    if not value:
        raise ArithmeticError(name)
    stats[name] += 1


def prune(ptr, bound):
    n = len(ptr)
    free = set(range(n))
    removed = set()
    cycles = 0
    while free:
        v = min(free)
        chain = []
        while v in free:
            free.remove(v)
            chain.append(v)
            v = ptr[v]
        if v in chain:
            cycle = chain[chain.index(v):]
            require("cycle", len(cycle) >= 2)
            removed.add(max(cycle, key=bound.__getitem__))
            cycles += 1
    keep = set(range(n))-removed
    for _ in range(n):
        keep -= keep & (keep-{ptr[i] for i in keep})
    require("forest", not keep)
    stats["multiple_cycles"] += int(cycles > 1)
    return prod(w for j, w in enumerate(bound) if j not in removed)


def directed():
    # X_i is uniform on a three-point space. The number of allowed states
    # at i may change with its pointer, also for a prescribed fixed witness.
    for n in range(1, 6):
        ptrs = [[j for j in range(-1, n) if j != i] for i in range(n)]
        for ptr in product(*ptrs):
            count = tuple((i+2*ptr[i]+n) % 3 + 1 for i in range(n))
            bound = tuple(F(c, 3) for c in count)
            cost = prune(ptr, bound)
            require("half power", cost**2 <= prod(bound))
            if n > 4:
                continue
            successes = 0
            for sample in product(range(3), repeat=n):
                ok = all((sample[i]-(sample[j] if j >= 0 else 0)-i) % 3 < count[i]
                         for i, j in enumerate(ptr))
                successes += int(ok)
            require("conditional", F(successes, 3**n) <= cost)


def filtration():
    for size in range(1, 6):
        for weights in product((F(3), F(7, 2), F(4), F(9, 2), F(6)), repeat=size):
            depth = 2+ceil(4+sum(max(w-4, 0) for w in weights))
            w = 4+sum(x-4 for x in weights)
            require("terminal", w-depth <= -2)
            for p in range(depth+1):
                upper = w-p
                even = upper.denominator == 1
                gain = upper+1 if even and upper >= 0 else 0
                if even:
                    require("jet", upper-gain <= -1)
                if size == 1 and weights[0] == F(9, 2) and p > 0:
                    require("last", (upper >= F(7, 2)) == (p == 1))
                if size == 1 and weights[0] == F(7, 2) and p > 0:
                    require("empty", upper < F(7, 2))
    for D in range(1, 12):
        for p, q in product(range(15), repeat=2):
            if p+q >= D:
                require("tail", min(p, D)+min(q, D) >= D)


def transport():
    # Two changes of frame do not commute. Check the order in the
    # backward solve on a zero-reading remainder with a forcing at each step.
    def mv(a, x):
        return a[0]*x[0]+a[1]*x[1], a[2]*x[0]+a[3]*x[1]

    def inv(a):
        d = a[0]*a[3]-a[1]*a[2]
        return tuple(F(z, d) for z in (a[3], -a[1], -a[2], a[0]))

    def add(x, y, sign=1):
        return tuple(a+sign*b for a, b in zip(x, y))

    for n in range(1, 11):
        for choices in product([(3, 1, 0, 3), (3, 0, -1, 3)], repeat=n):
            force = [(F(j+1, 3**(n-j)), F(n-j, 5**j)) for j in range(n)]
            phys = (F(1), F(-1, 11))
            down = [None]*n+[phys]
            for i in reversed(range(n)):
                down[i] = add(mv(choices[i], down[i+1]), force[i])
            norm = phys
            for j in range(n):
                part = force[j]
                for a in choices[j:]:
                    part = mv(inv(a), part)
                norm = add(norm, part)
            for a in reversed(choices):
                norm = mv(a, norm)
            require("ordered", norm == down[0])
            z = (F(), F())
            for j, a in enumerate(choices):
                z = mv(inv(a), add(z, force[j], -1))
            for j in reversed(range(n)):
                z = add(mv(choices[j], z), force[j])
            require("zero", z == (0, 0))


def ward():
    # Simultaneous component errors, including the corners of the Cauchy box.
    for c, s, t in product([F(-2), F(-1, 11), F(1, 7), F(3)], repeat=3):
        D, loss = abs(c*t), max(abs(c), abs(s), abs(t))+1
        e = D/(16*loss)
        for step in product((-e, e), repeat=6):
            x, y, z, w, u, v = step
            delta = x*v-(c+y)*(t+u)
            P = w*(t+u)-(s+z)*v
            require("margin", abs(delta) >= 3*D/4)
            require("quotient", abs(P/delta) <= 8*loss*e/D)


if __name__ == "__main__":
    directed()
    filtration()
    transport()
    ward()
    require("cyclic sample", stats["multiple_cycles"] > 0)
    print("PASS", dict(stats))
