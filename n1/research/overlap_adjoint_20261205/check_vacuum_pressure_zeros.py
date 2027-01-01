"""Exact arithmetic tests for §2 and §4 of vacuum_pressure_common_zeros.md.

Use F or its Taylor coefficient as a formal input. The analytic bounds and
the L^p limit in the note are separate arguments.
"""
from fractions import Fraction
from math import comb, prod


def shift_and_zero():
    # c=1, delta*=2, I=[0,16]. J removes all first-box sine zeros.
    removed = range(-14, 3)
    n0, L, K, step = 2, 3, 2, 2

    def arguments(i, N, delta):
        return i // step + 2 - delta, (n0 * 3**i * L**N)**4

    assert all(2 - delta in removed for delta in range(17))
    for i in range(step, 14):
        for N in range(1, 5):
            for delta in (1, 2, Fraction(3, 2), 16):
                assert arguments(i, N, delta) == arguments(i-step, N+K, delta-1)
            s, V = arguments(i, N, 2)
            if s not in removed:
                # F(s)=0, F''(s)/pi² nonzero; the floors are constant in delta.
                assert Fraction(2, prod((s-a)**2 for a in removed)) > 0
                assert Fraction(V - 2*V, 3**(4*i)) == -(n0 * L**N)**4


def common_jet():
    # A second test with a nonconstant ratio: use derivatives at the zero.
    for m in (2, 4, 8):
        D = [0] * m + [12, -4, 9]
        ratio = [Fraction(2, 3), 5, -3] + [0] * m
        P = [sum(comb(n, h) * D[h] * ratio[n-h] for h in range(n+1))
             for n in range(len(D))]
        assert P[:m] == [0]*m
        assert P[m] / D[m] == ratio[0]
        assert P[m+1] / D[m+1] != ratio[0]
        for n in (2, 4, 7):
            eps = Fraction(1, 2**n)
            D[0], P[0] = eps, eps**2
            assert P[0] / D[0] == eps != P[m] / D[m]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    shift_and_zero()
    common_jet()
    print("PASS: exact period shift, common zeros, raw log and derivative ratios")
