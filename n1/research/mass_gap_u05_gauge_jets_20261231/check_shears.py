"""Check the two infinitesimal actions against derivatives of actual polynomial inputs.

All entries are ordinary derivatives at the origin, with no factorials
in the data. The parameter of the shear is truncated after degree one.
This test is independent of the Lean elaborator and has no score role.
"""

from functools import cache
from hashlib import sha256
from itertools import product
from math import comb

AXES = range(4)
ZERO = (0, 0, 0)


def plus(*vectors):
    return tuple(map(sum, zip(*vectors))) if vectors else ZERO


def scale(c, v):
    return tuple(c * x for x in v)


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w - z*v, z*u - x*w, x*v - y*u)


@cache
def partitions(xs):
    # Duplicate terms for repeated directions are essential in Leibniz's rule.
    if not xs:
        return (((), ()),)
    left = [((xs[0],) + a, b) for a, b in partitions(xs[1:])]
    right = [(a, (xs[0],) + b) for a, b in partitions(xs[1:])]
    return tuple(left + right)


@cache
def datum(field, xs):
    """A fixed polynomial jet for each gauge direction or spin component."""
    if len(xs) > 4:
        return ZERO
    tag = bytes((field, *sorted(xs)))
    return tuple(x % 17 - 8 for x in sha256(tag).digest()[:3])


# Use 0..3 for the potential and 4..7 for a spinor coefficient.
# For an axis i -> j shear the displacement is x_i^p/p!, p in {1,2}.
@cache
def input_jet(field, xs, variation):
    if not variation:
        return datum(field, xs)
    i, j, p = variation
    count = xs.count(i)

    def times_x(d, f, extra):
        if count < d:
            return ZERO
        rest = list(xs)
        for _ in range(d):
            rest.remove(i)
        return scale(comb(count, d), datum(f, extra + tuple(rest)))

    composed = times_x(p, field, (j,))
    return plus(composed, times_x(p-1, j, ())) if field == i else composed


def bracket(f, g, xs, variation):
    # First-order variation of the bracket, including its position derivatives.
    terms = []
    for a, b in partitions(xs):
        terms.append(cross(f(a, variation), g(b, ())))
        if variation:
            terms.append(cross(f(a, ()), g(b, variation)))
    return plus(*terms)


@cache
def observed(ds, base, xs, variation):
    """Direct differentiation of curvature and ordered covariant derivatives."""
    if ds:
        k, tail = ds[0], ds[1:]
        return plus(
            observed(tail, base, (k,) + xs, variation),
            bracket(lambda a, v: input_jet(k, a, v),
                    lambda a, v: observed(tail, base, a, v), xs, variation),
        )
    if len(base) == 1:
        return input_jet(4 + base[0], xs, variation)
    r, s = base
    return plus(
        input_jet(s, (r,) + xs, variation),
        scale(-1, input_jet(r, (s,) + xs, variation)),
        bracket(lambda a, v: input_jet(r, a, v),
                lambda a, v: input_jet(s, a, v), xs, variation),
    )


def replace(word, pos, j):
    return word[:pos] + (j,) + word[pos+1:]


def rule(ds, base, i, j, p, *, omit_tensor=False, omit_repeat=False):
    """Slot replacement for linear shears and weighted deletion for bends."""
    tensor = base if len(base) == 2 and not omit_tensor else ()
    terms = []
    if p == 1:
        for pos, k in enumerate(ds):
            if k == i:
                terms.append(observed(replace(ds, pos, j), base, (), ()))
        for pos, k in enumerate(tensor):
            if k == i:
                terms.append(observed(ds, replace(base, pos, j), (), ()))
    else:
        assert i == j
        for pos, k in enumerate(ds):
            if k == i:
                weight = tensor.count(i)
                if not omit_repeat:
                    weight += ds[pos+1:].count(i)
                reduced = ds[:pos] + ds[pos+1:]
                terms.append(scale(weight, observed(reduced, base, (), ())))
    return plus(*terms)


def check():
    bases = list(product(AXES, repeat=2)) + [(a,) for a in AXES]
    letters = [(ds, b) for d in range(4) for ds in product(AXES, repeat=d) for b in bases]
    digest = sha256()
    rows = []
    # A non-Abelian test. Swapping two derivatives must produce the curvature bracket.
    active = 0
    for i, j, b in product(AXES, AXES, bases):
        commutator = plus(observed((i, j), b, (), ()),
                          scale(-1, observed((j, i), b, (), ())))
        exact = cross(observed((), (i, j), (), ()), observed((), b, (), ()))
        assert commutator == exact
        active += commutator != ZERO
    assert active > 0
    print(f"{len(letters)} letters, {active} nonzero ordered commutators")
    for p in (1, 2):
        tests = nonzero = missed = 0
        for i, j in product(AXES, AXES):
            if p == 2 and i != j:
                continue
            for ds, base in letters:
                target = observed(ds, base, (), (i, j, p))
                actual = rule(ds, base, i, j, p)
                assert target == actual, (ds, base, i, j, p, target, actual)
                wrong = rule(ds, base, i, j, p, omit_tensor=p == 1, omit_repeat=p == 2)
                missed += wrong != target
                nonzero += actual != ZERO
                tests += 1
                digest.update(f"{p} {i} {j} {ds} {base} {target} {wrong}\n".encode())
        assert missed > 0
        print(f"p={p} checks={tests} nonzero={nonzero} errors detected={missed}")
        rows.append((tests, nonzero, missed))
    return active, rows, digest.hexdigest()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    result = check()
    print("SHA-256", result[2])
    assert result == (
        168, [(27200, 14400, 6120), (6800, 1520, 704)],
        "a557a43f11a7635a505fb830121893f083a506698c430dd617fd76d9158d036f",
    )
