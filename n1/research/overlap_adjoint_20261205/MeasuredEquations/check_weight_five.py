"""Four distinct axes, exact integer-scaled SU(2) links and clover test.

q / sqrt(L) is a link. Adjoint rotations use denominator L and
plaquettes denominator L². No sampling assertion is made.
"""
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from random import Random
from runpy import run_path

ops = run_path(str(Path(__file__).with_name('check_plaquette.py')))
qmul, inv, rotate, dot, cross, times, add = (
    ops[name] for name in ('qmul', 'inv', 'rotate', 'dot', 'cross', 'times', 'add'))


def sub(x, y):
    return add(x, times(-1, y))


def shift(x, k, delta=1, n=4):
    y = list(x)
    y[k] = (y[k]+delta) % n
    return tuple(y)


def loop(U, x, k, j):
    return [U[k][x], U[j][shift(x, k)], inv(U[k][shift(x, j)]), inv(U[j][x])]


def multiply(seq):
    v = (1, 0, 0, 0)
    for q in seq:
        v = qmul(v, q)
    return v


def clover(U, x, k, j):
    # Use all four literal cyclic rotations with their actual base points.
    a = shift(x, k, -1)
    b = shift(x, j, -1)
    starts = [x, a, shift(a, j, -1), b]
    p = (0, 0, 0)
    for step, base in enumerate(starts):
        q = loop(U, base, k, j)
        p = add(p, multiply(q[step:] + q[:step])[1:])
    return p  # denominator 2L²


def trial(axes, coordinates, radius):
    mu, nu, lam, kap = axes
    L = radius**2 + 3
    U = [{x: (radius, *v) for x, v in axis.items()} for axis in coordinates]
    sites = list(U[0])
    P = {x: clover(U, x, lam, kap) for x in sites}
    D = {x: sub(times(L, P[x]), rotate(U[nu][x], P[shift(x, nu)])) for x in sites}
    V = {x: add(times(L, P[x]), rotate(U[mu][x], P[shift(x, mu)])) for x in sites}
    # Direct left plus right variation of the fundamental mu link.
    # The common extra denominator is 4L².
    dU = {x: add(qmul((0, *P[x]), U[mu][x]),
                 qmul(U[mu][x], (0, *P[shift(x, mu)]))) for x in sites}
    linear = quadratic = 0
    for x in sites:
        n = shift(x, nu)
        q = loop(U, x, mu, nu)
        p = multiply(q)
        du = add(multiply([dU[x], *q[1:]]),
                 multiply([*q[:2], inv(dU[n]), q[3]]))[1:]
        # Independent formula with the adjoint forward and backward factors.
        tv = rotate(U[nu][x], V[n])
        plus = add(times(p[0], V[x]), cross(V[x], p[1:]))
        minus = add(times(p[0], tv), cross(p[1:], tv))
        if times(L**2, du) != sub(times(L, plus), minus):
            raise ArithmeticError(('two-link derivative', axes, x))
        z = add(times(L, D[x]), rotate(U[mu][x], D[shift(x, mu)]))
        linear += dot(D[x], du)
        quadratic += dot(z, z)
    if quadratic <= 0 or linear <= 0:
        raise ArithmeticError(('empty or wrong sign', axes, radius))
    return abs(Fraction(2*L*linear, quadratic)-1)


def independent_sites(axes, n):
    mu, nu, lam, kap = axes
    even = set(product(range(0, n, 2), repeat=4))
    selected = {x for x in even if x[kap] != 0}
    columns = {x[:kap]+x[kap+1:] for x in selected}
    if 16*len(selected) != n**3*(n-2) or 32*len(selected) < n**4:
        raise ArithmeticError("density")

    def check_site(x, free):
        all_free = []
        for delta, epsilon in product((0, 1), repeat=2):
            y = shift(shift(x, mu, delta, n), nu, epsilon, n)
            # The lambda column in each backward link is fixed.
            if shift(y, lam, -1, n)[lam] % 2 != 1:
                raise ArithmeticError("column collision")
            for i, j in product((0, -1), repeat=2):
                z = shift(shift(y, lam, i, n), kap, j, n)
                if z[kap] == n-1 and z[:kap]+z[kap+1:] in columns:
                    return False  # the seam depends on the whole free column
                if z in free:
                    all_free.append(z)
        if all_free != [x]:
            raise ArithmeticError(('free plaquette collision', axes, x))
        return True

    if not all(check_site(x, selected) for x in selected):
        raise ArithmeticError("seam read in corrected selection")
    if any(check_site(x, even) for x in even-selected):
        raise ArithmeticError("missed dependent seam in old selection")
    return len(selected), len(even-selected)


def reconstruct_columns(axes, rng):
    """n=4. Alter one independent plaquette and solve for all later links.

    The links are unit quaternion basis elements in Q8. The code for Z
    below uses the four literal cyclic clover leaves and no factorization.
    """
    mu, nu, lam, kap = axes
    sites = list(product(range(4), repeat=4))
    group = [tuple(s*int(i == k) for i in range(4))
             for k, s in product(range(4), (-1, 1))]
    U = [{x: rng.choice(group) for x in sites} for _ in range(4)]
    free = [x for x in product((0, 2), repeat=4) if x[kap] == 2]
    w = {x: multiply(loop(U, x, lam, kap)) for x in sites if x[kap] < 3}

    def value(A, x):
        def difference(y):
            return sub(clover(A, y, lam, kap),
                       rotate(A[nu][y], clover(A, shift(y, nu), lam, kap)))
        return add(difference(x), rotate(A[mu][x], difference(shift(x, mu))))

    baseline = {x: value(U, x) for x in free}
    errors, comparisons = 0, 0
    for z in free:
        alt = next(q for q in group if q[1:] != w[z][1:])
        A = [row.copy() for row in U]
        x = shift(z, kap, -2)
        for _ in range(3):
            p = alt if x == z else w[x]
            A[lam][shift(x, kap)] = multiply(
                [inv(U[kap][x]), inv(p), A[lam][x], U[kap][shift(x, lam)]])
            if multiply(loop(A, x, lam, kap)) != p:
                raise ArithmeticError("plaquette reconstruction")
            x = shift(x, kap)
        # The numerator returned by clover is twice the clover vector.
        for x in free:
            actual = sub(value(A, x), baseline[x])
            expected = sub(alt[1:], w[z][1:]) if x == z else (0, 0, 0)
            if actual != expected:
                raise ArithmeticError(('conditional translation', axes, x, z))
            comparisons += 1
        x0 = shift(z, kap, -2)
        errors += value(A, x0) != value(U, x0)
    if not errors:
        raise ArithmeticError("old site selection was not challenged")
    return comparisons, errors


def main():
    rng = Random(1559)
    coord = [{x: tuple(rng.choice((-1, 1)) for _ in range(3))
              for x in product(range(4), repeat=4)} for _ in range(4)]
    count = valid = rejected = translates = failures = 0
    maxerr = F0 = Fraction(0)
    for axes in permutations(range(4)):
        for n in (4, 6, 8, 10):
            good, bad = independent_sites(axes, n)
            valid += good
            rejected += bad
        total, errors = reconstruct_columns(axes, rng)
        translates += total
        failures += errors
        for radius in [1024, 65536]:
            diff = trial(axes, coord, radius)
            if not F0 <= diff < Fraction(4, radius):
                raise ArithmeticError(('leading norm', axes, radius, diff))
            if radius == 65536:
                maxerr = max(maxerr, diff)
            count += 4**4
    print('PASS', count, 'integer two-link identities and',
          valid, 'independent-site checks. Max leading relative error at radius 65536',
          f'{float(maxerr):.4g}')
    print('PASS', rejected, 'seam reads rejected,', translates, 'reconstructed translations,',
          failures, 'old-site dependencies witnessed')


if __name__ == '__main__':
    main()
