"""Probe the coefficient, zero-free disk and binomial inequalities.

Synthetic positive mixtures give independently known zero disks. The
examples only test inequalities used in the proof at fixed degrees.
"""

from math import comb, exp, pi
import numpy as np
from numpy.polynomial.polynomial import polyval


def require(ok, reason):
    if not ok:
        raise SystemExit("FAIL " + str(reason))


def trial(p, rng):
    fields = []
    for j in range(7):
        r = int(rng.integers(0, p//2+1)) if j else 0
        a = np.zeros(r+1)
        a[-1] = 1
        for x in rng.uniform(.12, .81, size=(p-r)//2):
            a = np.convolve(a, [x, 0., 1-x])
        fields.append(np.pad(a, (0, p+1-len(a))))
    a = rng.dirichlet(np.ones(len(fields))) @ np.stack(fields)
    require(abs(a.sum()-1) < 1e-12 and a[0] > 0, "mass one and normalization")
    c = a/a[0]
    g = np.array([sum(comb(p-j, k-j)*c[j] for j in range(k+1))
                  for k in range(p+1)])
    tests = sorted(set(min(p, 2**(k+1)) for k in range(p.bit_length())))
    h = max(1., max(g[j]**(1/j) for j in tests))
    require(all(c[j] <= (h**(2*j))*(1+1e-12) for j in range(p+1)), "domination")
    reference = 1/(2*h*h)
    require(polyval(reference, c) <= 2+1e-12, "positive reference")
    zeros = np.roots(c[::-1])
    residuals = np.abs(polyval(zeros, c))/polyval(np.abs(zeros), c)
    require(max(residuals) < 2e-10, "independent root residual")
    nearest = min(abs(zeros))
    require(nearest >= reference*(1-1e-10), "positive coefficient disk")
    radius = .9*nearest
    require(polyval(radius/p, c) <= exp(1.)+1e-12, "inward comparison")
    count = 0
    for z in np.exp(2j*pi*np.arange(23)/23):
        for r in (reference/3, reference, .99*radius, 1.2*radius):
            v = polyval(z*r, c)
            require(abs(v) <= exp(p*r/radius)*(1+1e-10), "factor inequality")
            if r <= reference/3:
                require(abs(v-1) <= .2+1e-10, "geometric series")
            t = z*r
            expected = (1+t)**p*polyval(t/(1+t), c)
            require(abs(polyval(t, g)-expected) < 1e-9*polyval(r, g), "complex lift")
            count += 1
    return count, int(any(abs(x.real) > 1e-5 for x in zeros))


def run():
    rng = np.random.default_rng(8221)
    tests = [trial(p, rng) for p in range(2, 23, 2) for _ in range(6)]
    count = sum(b for _, b in tests)
    require(count > 0, "insensitive to non-imaginary roots")
    print("PASS", sum(a for a, _ in tests), "complex evaluations on",
          len(tests), "mixtures,", count, "with off-axis roots")


if __name__ == "__main__":
    run()
