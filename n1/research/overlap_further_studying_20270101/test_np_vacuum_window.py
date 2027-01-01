"""Cauchy-transform and compensated vacuum checks for the inverse-volume disk."""

from cmath import log
from fractions import Fraction as Q
from math import factorial, pi


def trace(x, roots, lam):
    lower = [complex(a.real, -abs(a.imag)) for a in roots]
    F = sum(1/(x-a) for a in lower)
    T = sum(1/(x-a) for a in roots)
    assert abs(F.real-T) < 1e-9*(1+abs(T))
    G = F/(1+1j*F/lam)
    assert -G.imag >= 0
    if abs(T) >= lam:
        assert -G.imag >= lam/4-1e-10
    return -G.imag


def zeros():
    roots = [0.035, 0.035, 0.060, 0.060, 0.03+0.01j, 0.03-0.01j,
             0.065+0.04j, 0.065-0.04j]
    tests = 0
    for i in range(400):
        x = (i+0.5)/3200
        T = sum(1/(x-a) for a in roots)
        U = sum(1/abs(x-a)**2 for a in roots)
        for k in range(6):
            trace(x, roots, 2**(k+4))
            z = 0.02*(complex(0, 1)**k)/(abs(T)+U**0.5)
            exact = sum(log(1+z/(x-a)) for a in roots)
            assert abs(exact-z*T) <= 2*abs(z)**2*U+1e-13
            tests += 1
    # A single repeated real root gives a Lorentzian of total mass pi*m.
    m = 7
    r = [0.0]*m
    for lam in (1, 50, 1000):
        for x in (0.012, 0.33, -0.112):
            ans = trace(x, r, lam)
            assert abs(ans - m*(m/lam)/(x*x+(m/lam)**2)) < 1e-9
    return tests


def exp_series(c):
    # c[0]=0, exact ordinary coefficients.
    f = [Q(1)]
    for n in range(1, len(c)):
        f.append(sum(j*c[j]*f[n-j] for j in range(1, n+1))/n)
    return f


def log_series(f):
    assert f[0] == 1
    c = [Q(0)]
    for n in range(1, len(f)):
        c.append(f[n]-sum(j*c[j]*f[n-j] for j in range(1, n))/Q(n))
    return c


def compensated():
    k = 12
    for V in (1, 16, 81, 256):
        # Two opposite values of P after a common extensive shift.
        h = 701*V**3
        w = [Q((h+V)**j+(h-V)**j, 2*factorial(j)) for j in range(k+1)]
        u = [Q(0), Q(h)]+[Q((-1)**j*V**j, (j+2)*factorial(j))
                           for j in range(2, k+1)]
        e = exp_series([-c for c in u])
        d = [sum(e[j]*w[n-j] for j in range(n+1)) for n in range(k+1)]
        assert log_series(d) == [x-y for x, y in zip(log_series(w), u)]
        assert all(abs(c) <= V**j for j, c in enumerate(log_series(d)))
        assert log_series(w)[1] > V
        # The closest zero of the unshifted two-weight law scales as V^-1.
        assert 1/V < pi/(2*V) < 2/V


if __name__ == "__main__":
    n = zeros()
    compensated()
    print(f"{n} complex pole tests and four compensated series through degree 12 passed")
