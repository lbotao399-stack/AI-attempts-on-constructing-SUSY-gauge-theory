"""Top-row and lifting checks, without constructing a perturbative charge."""

from fractions import Fraction as Q
from itertools import product
from math import factorial


def source_rows():
    tests = 0
    for p, u, xi, a, b, c in product((Q(2, 3), -1, 4), (0, 1, Q(3, 4)), (1, 3), range(3), range(3), range(3)):
        rho = -Q(u)/p
        assert u+rho*p == 0
        # a=L^2 C, b=L Nx X, c=Nx L X in an arbitrary component.
        component = Q(1, 7)
        image = (a-xi*component)-(a+rho*b)+rho*(c+b-c)
        assert image == -xi*component
        assert -xi*p != 0
        tests += 1
    return tests


def cuts():
    cases = (((10, 5), (6, 2)), ((14, 5), (10, 2)), ((16, 7), (12, 4)))
    for (n, r), (m, s) in cases:
        assert (n-4, r-3) == (m, s)
        assert (n-r)-(m-s) == 1
        assert (2*n+r+1)-(2*m+s) == 12
    assert (10+6, 5+2) == cases[-1][0]
    assert (6+6, 2+2) == (2+10, 2+2) == cases[-1][1]
    assert all((r+4*k-1 > 8) for r, k in product((2, 4), range(2, 17)))
    # After reading top weight w-k, exactly k maximal shifts can reach w.
    total = sum(1 for d in (0, 1, 2, 3, 4, 5)
               for seq in product((-2, -1, 0, 1), repeat=d)
               if (sum(seq) == d) == all(x == 1 for x in seq))
    assert total == sum(4**d for d in range(6))
    return total


def reuse():
    hits = 0
    for k, l, i, j in product(range(4), repeat=4):
        if k+l > 3 or i+j > 3:
            continue
        for r in range(min(l, i)+1):
            ins, outs = k+i-r, l+j-r
            change = outs-ins
            assert ins <= (6-change)//2
            assert ins+outs == k+l+i+j-2*r
            hits += 1
    return hits


def detector_conversion():
    for h, a, b in product((Q(1, 11), Q(3, 22), Q(-1, 55)), (1, -3, Q(7, 2)), (1, Q(-1, 9))):
        p = 3*h*h/(4*a*a*b)
        for f, z in product((2, 3, -1), repeat=2):
            assert 3*h*h/(4*Q(a,f)**2*(b*z)) == f*f*p/z
    for r in range(16):
        for s in range(16):
            # The Taylor shift must be made before the spectator factors leave the test.
            assert sum(Q(1, factorial(k)*factorial(r-k))*s**k*(-s)**(r-k)
                       for k in range(r+1)) == int(r == 0)


if __name__ == "__main__":
    detector_conversion()
    print("Fourth weight:", source_rows(), "signed rows,", cuts(), "cuts,", reuse(), "kernel compositions")
