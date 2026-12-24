"""Exact finite checks of spatial conditioning and prediction in vacuum units."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def check_conditioning():
    size = 8
    tests = 0
    for width, offset, support in [(1, 1, 4), (2, 1, 5), (3, 2, 6), (4, 3, 8)]:
        haar = Fraction(1, 2**width)
        for seed in range(1, 13):
            records = []
            for bits in product((0, 1), repeat=size):
                groups = [tuple(bits[(site + offset * slot) % size] for slot in range(width))
                          for site in range(support)]
                discrepancy = Fraction(groups.count((1,) * width), support) - haar
                vacuum = Fraction(int(bits[0] == 0), 2**(size - 1))
                top = vacuum + Fraction(1 + (sum(bits) * seed + bits[2]) % 11, 2**size)
                records.append((groups, discrepancy, top))
            for sign, denominator in product((-1, 1), (16, 8, 4)):
                threshold = Fraction(1, denominator)
                event = [row for row in records if sign * row[1] >= threshold]
                mass = sum(row[2] for row in event)
                if not mass:
                    continue
                variation = 0
                for site in range(support):
                    histogram = Counter()
                    for groups, _, weight in event:
                        histogram[groups[site]] += weight
                    variation += sum(abs(histogram[group] / mass - haar)
                                     for group in product((0, 1), repeat=width)) / 2
                signed = sign * sum(discrepancy * weight for _, discrepancy, weight in event) / mass
                assert threshold <= signed <= variation / support
                tests += 1
    return tests


def check_product_tail():
    tests = 0
    for size, threshold in product(range(4, 37), (Fraction(1, 8), Fraction(1, 4))):
        boundary = (Fraction(1, 2) + threshold) * size
        start = (boundary.numerator + boundary.denominator - 1) // boundary.denominator
        tail = Fraction(sum(comb(size, marks) for marks in range(start, size + 1)), 2**size)
        tilt = 1 + 4 * threshold
        assert tail <= ((1 + tilt) / 2)**size / tilt**start
        tests += 1
    return tests


def check_inverse_fit():
    cases = 0
    for denominator in range(3, 40):
        tolerance = Fraction(1, denominator)
        for numerator in range(denominator + 1):
            observed = Fraction(numerator, denominator)
            base = Fraction(1, 3)
            weight = Fraction(2 + numerator, denominator**2)
            for real, imaginary in [(0, 0), (1, 0), (Fraction(1, 5), Fraction(2, 5))]:
                response_square = real**2 + imaginary**2
                assert response_square == real
                pred, pred_at_haar = 1 + observed, 1 + base
                loss = 1 - 2 * pred * real + pred**2 * response_square
                haar_loss = 1 - 2 * pred_at_haar * real + pred_at_haar**2 * response_square
                assert abs(loss - haar_loss) <= 6 * abs(observed - base)
                bound = weight * (tolerance**2 if abs(observed - base) <= tolerance else 1)
                assert weight * (pred - pred_at_haar)**2 * response_square <= bound
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_conditioning()} exact signed spatial-conditioning cases")
    print(f"{check_product_tail()} exact finite product-tail comparisons")
    print(f"{check_inverse_fit()} exact squared-output and inverse-fit cases")
    assert Fraction(1, 16) - Fraction(1, 800) - Fraction(3, 50) == Fraction(1, 800)
    assert Fraction(3, 8) - Fraction(1, 3) == Fraction(1, 24)
