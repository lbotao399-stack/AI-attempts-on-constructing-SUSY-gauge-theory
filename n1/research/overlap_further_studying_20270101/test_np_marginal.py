"""Exact checks on the spatial polarization and the scalar calibration."""
from fractions import Fraction as Q
from math import factorial
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_chiral import K, Pair, mul_even, log_even


def check():
    # Arbitrary derivative samples satisfy the Leibniz identity pointwise.
    for x, f, df in ((1, 3, -5), (0, 0, 2), (-7, 4, 11)):
        assert (2*x*f+x*x*df)*df-(f+x*df)**2 == -f*f
    x, f = [-2, 0, 5], [1, 4, 3]
    modes = [[1, 2, 3], [-1, 0, 2], [0, 5, -8]]
    pairs = {(i, j): sum((a[i]*b[j]-b[i]*a[j])**2
                          for k, a in enumerate(modes) for b in modes[:k])
             for i in range(len(f)) for j in range(len(f))}
    for diag in [0, 17, 10**20]:
        def gram(k, l):
            return sum((p+diag*(i == j))*x[i]**k*x[j]**l*f[i]*f[j]
                       for (i, j), p in pairs.items())
        assert 2*(gram(2, 0)-gram(1, 1)) == sum(
            p*(x[i]-x[j])**2*f[i]*f[j] for (i, j), p in pairs.items())
    for xi in [0, Q(7, 3)]:
        def local(a):
            return [Pair(a**k)/factorial(k) for k in range(K+1)]
        def raw(f, a):
            y = [Pair((xi*sum(f)**2)**k)/factorial(2*k) for k in range(K+1)]
            return mul_even(y, local(a*sum(z*z for z in f)))
        h = [3, -5, 2]
        for a in [0, -1, 10**12+1]:
            c = raw(h, a)[1]/sum(z*z for z in h)
            assert c == Pair(a)
            r = raw(f, a)
            assert log_even(r)[2] == Pair(-xi**2*sum(f)**4)/12
            assert mul_even(r, local(-c[0]*sum(z*z for z in f))) == raw(f, 0)
    print("Spatial moment, fourth cumulant and scalar calibration passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
