"""Check polynomial locality, scalar behavior and conditional product support."""
from fractions import Fraction
from itertools import product
from math import comb, cos, fsum, log, pi


def polynomial_checks():
    size = 27
    links = [Fraction((index % 5) + 1, 12) for index in range(size)]
    links[-1] *= -1

    def diagonal(values, site, exponent):
        row = {site: Fraction(1)}
        for _ in range(exponent):
            updated = {}
            for position, coefficient in row.items():
                forward, backward = (position + 1) % size, (position - 1) % size
                for destination, factor in [
                    (position, Fraction(3, 2)),
                    (forward, values[position]),
                    (backward, values[backward]),
                ]:
                    updated[destination] = updated.get(destination, 0) + coefficient * factor
            row = updated
        return row.get(site, Fraction(0))

    checks = 0
    changed = {3, 11, 26}
    replacement = [value + Fraction(1, 23) if index in changed else value
                   for index, value in enumerate(links)]
    for site, degree in product(range(size), range(10)):
        distance = min(delta for edge in changed for end in (edge, (edge+1) % size)
                       for delta in ((site-end) % size, (end-site) % size))
        if distance >= degree:
            assert diagonal(links, site, degree) == diagonal(replacement, site, degree)
            checks += 1
    assert diagonal(links, 0, 2) != diagonal(replacement, 0, 2)
    return checks


def scalar_checks():
    checks = 0
    for denominator, k in product((2, 4, 8), (1, 2, 6, 12, 24)):
        value = Fraction(1, denominator)
        argument = 1 - value**2
        sign = value * sum(Fraction(comb(2*j, j), 4**j) * argument**j for j in range(k+1))
        assert 0 <= 1 - sign <= value * argument**(k+1) / (1 - argument)
        checks += 1
    for height in (1/2, 1/4, 1/8):
        def scalar(x):
            y = x*x + height*height
            return (log(y) - height*height/y - height**4/(2*y*y)) / 4

        count = 1024
        angles = [pi*(j + 0.5)/count for j in range(count)]
        values = [scalar(2*cos(angle)) for angle in angles]
        degree = int(40 / height)
        coefficients = [fsum(value*cos(k*angle) for value, angle in zip(values, angles)) / count
                        for k in range(degree+1)]
        for j in range(129):
            angle = pi*j/128
            approximation = coefficients[0] + 2*fsum(
                value*cos(k*angle) for k, value in enumerate(coefficients[1:], 1)
            )
            assert abs(approximation - scalar(2*cos(angle))) < 1e-8
            checks += 1
    return checks


def conditional_checks():
    checks = 0
    for seed, exterior in product(range(1, 12), range(4)):
        weights = [
            [0, 1 + seed + exterior, 2 + i, 3 + seed % (i+2)]
            for i in range(3)
        ]
        points = list(product(range(4), repeat=3))
        base = {x: weights[0][x[0]] * weights[1][x[1]] * weights[2][x[2]] for x in points}
        tilt = {x: 1 + Fraction((seed + x[0]*x[2] + x[1] + exterior) % 5, 17) for x in points}
        first_total = sum(base.values())
        second_total = sum(base[x] * tilt[x] for x in points)
        for masks in product(((0, 1), (0, 2, 3), (1, 3), (0,)), repeat=3):
            good = [x for x in points if all(v in mask for v, mask in zip(x, masks))]
            independent = Fraction(1)
            for i, mask in enumerate(masks):
                independent *= Fraction(sum(weights[i][j] for j in mask), sum(weights[i]))
            assert Fraction(sum(base[x] for x in good), first_total) == independent
            actual = sum(base[x]*tilt[x] for x in good) / second_total
            assert Fraction(17, 21)*independent <= actual <= Fraction(21, 17)*independent
            checks += 1
    return checks


if __name__ == "__main__":
    print(f"{polynomial_checks()} exact thermal polynomial locality cases")
    print(f"{scalar_checks()} scalar evaluations, including 387 numerical polynomial comparisons")
    print(f"{conditional_checks()} exact conditional support and product comparisons")
