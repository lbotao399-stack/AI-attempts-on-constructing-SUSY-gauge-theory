"""Exact tests of the covariant Leibniz remainder and support condition.

The inputs are real Taylor derivatives at one point, with integer
components. Each finite list can be realized by Taylor polynomials.
Compare evaluation in the given order with a recursive sorting routine.
No lattice or asymptotic equality is inferred from this test.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product


def require(test, label):
    if not test:
        raise ArithmeticError(f"jet regression in {label}")


axes = range(4)
spin = 4


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c*a for a in x)


def cross(x, y):
    return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))


@lru_cache(maxsize=None)
def split(ds):
    """Ordered subsequences with their multiplicities."""
    choices = Counter()
    for m in product((0, 1), repeat=len(ds)):
        choices[tuple(tuple(d for d, j in zip(ds, m) if i == j) for i in range(2))] += 1
    return tuple(choices.items())


def at(seed, frame):
    @lru_cache(maxsize=None)
    def bare(field, indices):
        if not isinstance(field, tuple):
            # Mixed partials are indexed by sorted lists.
            code = seed*113 + field*67
            for i in indices:
                code = (19*code + 7*i + 2) % 997
            return frame(tuple(((code+3*j+1)**(j+2) % 17)-8 for j in range(3)))
        mu, nu = field
        t = add(bare(nu, derivative(indices, mu)), scale(-1, bare(mu, derivative(indices, nu))))
        for (l, r), c in split(indices):
            t = add(t, scale(c, cross(bare(mu, l), bare(nu, r))))
        return t

    def derivative(indices, mu):
        return tuple(sorted((*indices, mu)))

    @lru_cache(maxsize=None)
    def cov(ds, field, indices=()):
        # Independent evaluation by ordinary differentiation. This
        # recursion only expands the definition of one covariant step.
        if not ds:
            return bare(field, indices)
        mu, rest = ds[0], ds[1:]
        t = cov(rest, field, derivative(indices, mu))
        for (l, r), c in split(indices):
            t = add(t, scale(c, cross(bare(mu, l), cov(rest, field, r))))
        return t

    @lru_cache(maxsize=None)
    def ordered(ds):
        for i, (mu, nu) in enumerate(zip(ds, ds[1:])):
            if mu <= nu:
                continue
            head, tail = ds[:i], ds[i+2:]
            t = ordered(head + (nu, mu) + tail)
            for (l, r), c in split(head):
                require(4 + 2*len(l) + 3 + 2*len(r+tail) == 3 + 2*len(ds), "weight")
                t = add(t, scale(c, cross(cov(l, (mu, nu)), ordered(r+tail))))
            return t
        return cov(ds, spin)

    return cov, ordered


def jet_checks():
    def rotate(v):
        return v[2], -v[0], -v[1]

    plain, sorted_plain = at(5, tuple)
    turned, sorted_turned = at(5, rotate)
    cases = [ds for k in range(7) for ds in product(axes, repeat=k)]
    cases += [(3, 2, 1, 0)*2, (2, 1)*4, (1, 1, 1, 2, 3, 0, 2)]
    naive = prefix = 0
    for ds in cases:
        v = plain(ds, spin)
        require(v == sorted_plain(ds), "covariant commutator expansion")
        require(rotate(v) == turned(ds, spin) == sorted_turned(ds), "oriented rotation")
        if v != plain(tuple(sorted(ds)), spin):
            naive += 1
        if len(ds) == 3 and ds[1] > ds[2]:
            rho, mu, nu = ds
            missing = add(plain((rho, nu, mu), spin),
                          cross(plain((), (mu, nu)), plain((rho,), spin)))
            if missing != v:
                prefix += 1
    require(naive > 0 and prefix > 0, "missing curvature and derivative controls")
    return len(cases), naive, prefix


def support_checks():
    orders = list(permutations(axes))
    inputs = [ds for k in range(4) for ds in product(axes, repeat=k)]
    masks = {ds: {i for i, order in enumerate(orders)
                  if tuple(sorted(ds, key=order.index)) == ds} for ds in inputs}
    total = rejected = 0
    for d, f in product(inputs, repeat=2):
        total += 1
        valid = masks[d] & masks[f]
        if len(d)+len(f) <= 2:
            require(valid, "short common order")
        if not valid:
            rejected += 1
    cycle = [masks[d] for d in ((0, 1), (1, 2), (2, 0))]
    require(all(a & b for a, b in product(cycle, repeat=2)) and not set.intersection(*cycle),
            "pairwise order versus global order")
    require(not masks[(0, 1, 0)] and not masks[(0, 1)] & masks[(1, 0)], "repeated block")
    return total, rejected


if __name__ == "__main__":
    cases, naive, prefix = jet_checks()
    total, rejected = support_checks()
    print(f"PASS {cases} ordered derivatives in two frames, {naive} naive and {prefix} "
          f"incomplete expansions distinguished, {total} string pairs, {rejected} rejected")
