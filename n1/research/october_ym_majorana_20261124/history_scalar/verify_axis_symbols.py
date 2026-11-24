"""Exact alias traces obtained from the Chebyshev spectral polynomial."""

from fractions import Fraction


def reciprocal_power_sums(b, h):
    # 2(1-T_b(1-y/2))-h has the full alias spectrum as its multiset of roots.
    last = [Fraction(1), 0, 0, 0]
    current = [Fraction(1), Fraction(-1, 2), 0, 0]
    for _ in range(1, b):
        shifted = [0] + current[:-1]
        future = [2 * x - y - z for x, y, z in zip(current, shifted, last)]
        last, current = current, future
    polynomial = [-2 * a for a in current]
    polynomial[0] += 2 - h
    # Series for -y Q'(y)/Q(y); the constant h>0 avoids every zero alias.
    sums = [0]
    for k in (1, 2, 3):
        numerator = -k * polynomial[k] - sum(polynomial[l] * sums[k-l]
                                              for l in range(1, k))
        sums.append(numerator / polynomial[0])
    return sums


def main():
    for j in range(6):
        b = 3**j
        t = Fraction(1, b*b)
        for h in map(Fraction, ('1/8', '1', '2', '17/5', '4')):
            _, first, second, third = reciprocal_power_sums(b, h)
            assert first * h == b**2
            transverse = h * second / b**4
            longitudinal = h**2 * third / b**6
            for s in range(j):
                d = 3**s
                _, a, c, _ = reciprocal_power_sums(d, h)
                transverse += h * a / d**4
                longitudinal += h**2 * c / d**6
            assert h * transverse == 1 + Fraction(23, 24) * (1-t) * h
            assert h * longitudinal == (1 + Fraction(7, 8) * (1-t) * h
                                        + (1-t) * (13*t-1) * h**2 / 96)
    print('PASS exact fractions in 30 complete alias and repeated-contact spectra, j=0,...,5')


if __name__ == '__main__':
    main()
