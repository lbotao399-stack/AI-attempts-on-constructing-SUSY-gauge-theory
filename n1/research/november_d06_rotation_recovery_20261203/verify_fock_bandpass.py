"""Exact arithmetic controls for the R103 clustered pole bandpass.

This checks finite partial fractions and elementary envelope inequalities,
not the Wilson transfer inputs or asymptotic physical-band mass.
"""
from fractions import Fraction as F
from math import prod


def main():
    transforms = moments = envelopes = 0
    for n in range(1, 10):
        zz = [1 + F(i + 1, n * n) for i in range(2 * n)]
        cc = [
            4**n * (-z)**(n - 1)
            / prod(y - z for y in zz if y != z)
            for z in zz
        ]
        for d in range(n):
            assert sum(c * z**d for c, z in zip(cc, zz)) == 0
            moments += 1
        for t in [F(1, 1000), F(1, 7), F(9, 11), F(1), F(5, 3), F(77)]:
            b = (4 * t)**n / prod(t + z for z in zz)
            assert sum(c * t / (t + z) for z, c in zip(zz, cc)) == b
            transforms += 1
            peak = (4 * t / (1 + t)**2)**n
            assert peak / prod(zz) <= b <= peak
            envelopes += 1
    print(f"{transforms} exact multipole transforms; "
          f"{moments} vanishing power moments; "
          f"{envelopes} denominator envelopes")

    triples = 0
    for x in [F(0), F(1, 100), F(1, 4), F(1, 2), F(1)]:
        for t in [F(1, 50), F(1, 3), F(1), F(3), F(50)]:
            lhs = 5*t/(t+1)-8*t/(t+4-x)+3*t/(t+(3-x)**2)
            rhs = (
                t*((10*x-3*x*x)*t + (120-120*x+42*x*x-5*x**3))
                / ((t+1)*(t+4-x)*(t+(3-x)**2))
            )
            assert lhs == rhs and rhs > 0
            triples += 1
    kernels = 0
    for c in [F(-1), F(-2, 3), F(-1, 2), F(0), F(1, 4), F(3, 5), F(1)]:
        assert 5*c-8*(2*c*c-1)+3*(4*c**3-3*c) == 4*(c-1)**2*(3*c+2)
        kernels += 1
    print(f"{triples} exact positive finite-bin three-pole identities; "
          f"{kernels} exact time-kernel factorizations")


if __name__ == "__main__":
    main()
