"""Rational interval test of the normalized one-link SU(2) saddle response."""

from fractions import Fraction as F


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def scale(a, value):
    return tuple(sorted((a[0] * value, a[1] * value)))


def point(value):
    return value, value


def positive_ratio(a, b):
    assert a[0] >= 0 and b[0] > 0
    return a[0] / b[1], a[1] / b[0]


def haar_log_derivatives(z):
    # Finite SU(2) Haar series plus a positive geometric upper tail for Z, Z', Z''.
    maximum = int(z) + 32
    sums = [F(0), F(0), F(0)]
    term = F(1)
    for n in range(maximum + 2):
        k = 2 * n
        entries = term, k * term / z, k * (k - 1) * term / (z * z)
        if n == maximum + 1:
            tails = entries
            break
        sums = [x + y for x, y in zip(sums, entries)]
        term *= z * z / (4 * (n + 1) * (n + 2))
    n = maximum + 1
    # For any later n, this common ratio upper bound decreases.
    assert z*z*(2*n+2)*(2*n+1)/(4*(n+1)*(n+2)*(2*n)*(2*n-1)) < F(1, 2)
    values = [(x, x + 2*y) for x, y in zip(sums, tails)]
    first = positive_ratio(values[1], values[0])
    second = sub(positive_ratio(values[2], values[0]), (first[0]**2, first[1]**2))
    return first, second


# At a traceless prescribed V, integral exp[t Re tr((lambda I+s V)^* U)/2]/Z(ts)
# equals Z(t r)/Z(ts), with lambda=3/5 and r=(lambda^2+s^2)^(1/2).
s = F(4, 5)
r = F(1)
first_r = s / r
second_r = F(9, 25) / r**3
limit1 = F(3, 2) * (1/s - first_r/r)
limit2 = F(3, 2) * (-1/s**2 - second_r/r + (first_r/r)**2)
assert (limit1, limit2) == (F(27, 40), -F(1539, 800))

for t in (64, 128, 256):
    d_r, dd_r = haar_log_derivatives(t*r)
    d_s, dd_s = haar_log_derivatives(t*s)
    derivative1 = scale(sub(scale(d_r, first_r), d_s), t)
    derivative2 = add(scale(d_r, t*second_r), scale(sub(scale(dd_r, first_r**2), dd_s), t**2))
    for actual, leading, limit in (
        (derivative1, t*(first_r-1), limit1),
        (derivative2, t*second_r, limit2),
    ):
        err = sub(actual, point(leading + limit))
        assert max(abs(err[0]), abs(err[1])) < F(10, t)
print("6 exact rational interval bounds; one-loop derivatives 27/40 and -1539/800")
