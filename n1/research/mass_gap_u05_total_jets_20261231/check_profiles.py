"""Exact small examples for the insertion, lowering and reconstruction rules."""

from collections import Counter
from fractions import Fraction
from itertools import product

DIRECTIONS = range(4)


def check(ok, *case):
    if not ok:
        raise SystemExit(f"failed {case}")


def put(mu, xs):
    """The input need not be sorted. Do not sort its old suffix."""
    a = (mu - 1) % 4
    pos = next((i for i, b in enumerate(xs) if a <= b), len(xs))
    return xs[:pos] + (a,) + xs[pos:]


def insertions():
    total, pairs, unsorted = 0, 0, 0
    for length in range(7):
        for xs in product(DIRECTIONS, repeat=length):
            for mu in DIRECTIONS:
                total += 1
                a = (mu - 1) % 4
                ys = put(mu, xs)
                unsorted += tuple(sorted(ys)) != ys
                k = ys.index(a)
                check(ys[:k] + ys[k+1:] == xs, mu, xs)
                check(Counter(ys) == Counter(xs + (a,)), mu, xs)
                for nu in DIRECTIONS:
                    check(put(nu, ys) == put(mu, put(nu, xs)), mu, nu, xs)
                    pairs += 1
    check(unsorted > 0)
    print(total, "insertions,", unsorted, "unsorted outputs,", pairs, "commuting pairs")


def sum_terms(items):
    out = Counter()
    for w, c in items:
        out[w] += c
    return {w: c for w, c in out.items() if c}


def extend(p, op, axis):
    """Words are noncommutative tuples. Each slot carries a species and a list."""
    def terms():
        for w, c in p.items():
            for i, (fermion, ds) in enumerate(w):
                for d in op(axis, fermion, ds):
                    yield w[:i] + ((fermion, d),) + w[i+1:], c
    return sum_terms(terms())


def raise_one(axis, _fermion, ds):
    yield (axis,) + ds


def lower_one(axis, fermion, ds):
    if fermion:
        for j, a in enumerate(ds):
            if a == axis:
                yield ds[:j] + ds[j+1:]


def lower(p, axis):
    return extend(p, lower_one, axis)


def raise_at(p, axis):
    return extend(p, raise_one, axis)


def diff(p, q, c=1):
    return sum_terms([*p.items(), *((w, -c*b) for w, b in q.items())])


def check_commutators():
    # Test exactly the raw commutator. Two raw total derivatives need not commute.
    count = 0
    for species in product((0, 1), repeat=3):
        for a, b, c in product(DIRECTIONS, repeat=3):
            w = tuple(zip(species, ((a, b, a), (c,), (b, c))))
            p = {w: 1}
            for i, j in product(DIRECTIONS, repeat=2):
                comm = diff(lower(raise_at(p, j), i), raise_at(lower(p, i), j))
                target = {w: sum(species)} if i == j and any(species) else {}
                check(comm == target, w, i, j, comm)
                count += 1
    one = {((1, ()),): 1}
    check(raise_at(raise_at(one, 0), 1) != raise_at(raise_at(one, 1), 0))
    print(count, "raw commutators and a noncommuting pair before descent")


def monomial(x, axes):
    """Derivatives now commute, with x a tuple of four powers."""
    y = list(x)
    for axis in axes:
        if y[axis] == 0:
            return None, 0
        y[axis] -= 1
    factor = 1
    for i in DIRECTIONS:
        for k in range(y[i]+1, x[i]+1):
            factor *= k
    return tuple(y), factor


def contract(x, depth, charge):
    # D_i multiplies by p_i and K_i = charge * partial_{p_i}.
    normal = 1
    for r in range(depth):
        normal *= (sum(x) - r) * charge
    direct = sum(monomial(x, axes)[1] for axes in product(DIRECTIONS, repeat=depth))
    check(normal == direct * charge**depth, x, depth, charge)


def euler():
    cases = 0
    for degree in range(4):
        for x in product(range(degree + 1), repeat=4):
            if sum(x) != degree:
                continue
            for charge in range(5):
                for depth in range(degree + 2):
                    contract(x, depth, charge)
                    cases += 1
                bound = 2 * degree + 3 * charge
                sieve = Fraction(1)
                for j in range(1, bound+1):
                    sieve *= 1 - Fraction(charge, j)
                check(sieve == int(charge == 0), x, charge)
    print(cases, "normal-order identities including depth above degree")


def profiles():
    # Recover a mixed jet using the two minus signs. Omitting one must fail.
    count, missed_sign = 0, 0
    for x in product(range(3), repeat=4):
        for axes in product(DIRECTIONS, repeat=3):
            ys = ()
            for mu in axes:
                ys = put(mu, ys)
            ordinary = monomial(x, axes)
            test = tuple((a+1) % 4 for a in ys)
            y, c = monomial(x, test)
            decoded = (y, (-1)**len(axes) * (-1)**len(ys) * c)
            check(decoded == ordinary, x, axes)
            missed_sign += (y, -c) != ordinary
            count += 1
    check(missed_sign > 0)
    print(count, "mixed jets,", missed_sign, "detect an omitted sign")


if __name__ == "__main__":
    insertions()
    check_commutators()
    euler()
    profiles()
    print("PASS")
