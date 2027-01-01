"""Exact finite matrices in lift-ranks.md. No regulator errors are assumed."""
from fractions import Fraction as Q
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, matrix, product, solve


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def charge(c, j):
    """J C^+ in fixed row coordinates, real full row rank C."""
    c, j = matrix(c), matrix(j)
    ct = transpose(c)
    return product(product(j, ct), solve(product(c, ct), eye(len(c))))


def positive(a):
    """Positive index by rational symmetric congruence, zero pivots allowed."""
    a = matrix(a)
    if transpose(a) != a:
        raise ValueError("symmetric input required")
    count = 0
    while a:
        n = len(a)
        k = next((i for i in range(n) if a[i][i]), None)
        if k is None:
            pair = next(((i, j) for i in range(n) for j in range(i)
                         if a[i][j]), None)
            if pair is None:
                break
            # All diagonals vanish. Replace e_i by e_i + e_j.
            k, j = pair
            a[k] = [x+y for x, y in zip(a[k], a[j])]
            for row in a:
                row[k] += row[j]
        d = a[k][k]
        count += d > 0
        keep = [i for i in range(n) if i != k]
        a = [[a[i][j]-a[i][k]*a[k][j]/d for j in keep] for i in keep]
    return count


def doubled(real, imag):
    r, s = matrix(real), matrix(imag)
    if (len(r), len(r[0])) != (len(s), len(s[0])):
        raise ValueError("incompatible complex components")
    return [x+[-t for t in y] for x, y in zip(r, s)] + [
        y+x for x, y in zip(r, s)]


def interval(real, threshold, error=0, *, imag=None):
    """Enclose number of singular values strictly above a positive threshold.

    All quantities refer to the matrix after scaling. error is an externally
    certified operator-norm error bound between measured and desired matrices.
    """
    t, e = Q(threshold), Q(error)
    if e < 0 or t <= 0:
        raise ValueError("require nonnegative error and positive threshold")
    a = matrix(real) if imag is None else doubled(real, imag)
    factor = 1 if imag is None else 2
    if len(a) > len(a[0]):
        a = transpose(a)
    gram = product(a, transpose(a))

    def above(x):
        n = positive(add(gram, eye(len(a)), -x*x))
        if n % factor:
            raise ArithmeticError("complex multiplicity mismatch")
        return n//factor

    return above(t+e), above(t-e) if t >= e else len(a)//factor


def multiplicity(full_low, full_high, old_low, old_high):
    """Bounds from the four raw counts in order (4). dim T cancels."""
    a, b, c, d = full_low, full_high, old_low, old_high
    if any(x < 0 or x > y for x, y in (a, b, c, d)):
        raise ValueError("invalid rank interval")
    return a[0]-b[1]-c[1]+d[0], a[1]-b[0]-c[0]+d[1]
