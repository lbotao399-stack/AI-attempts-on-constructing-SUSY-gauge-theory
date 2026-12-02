"""Rational midpoint Grams, original divided differences and Wronskian proposals."""

from fractions import Fraction as F
from itertools import product


def check(steps, trial_mass, slope, gauge_shift):
    # Energies are twice log(base), so even and odd temporal half-cuts are rational.
    bases = [F(2, 3), F(1), F(1), F(101, 100), F(3, 2)]
    u = [(0, 2), (1, 0), (2, 3), (1, 1), (2, -1)]
    electric = [(3, 2), (0, 1), (1, -2), (3, 1), (-1, 4)]
    full = [sum(k*k for k in point) for point in u]
    fraction = [F(sum(a*b for a, b in zip(x, y)), norm)
                for x, y, norm in zip(electric, u, full)]
    sinhs = [(base**2 - base**-2)/2 for base in bases]
    wronskian = 0
    accepted = 0
    ordered = []
    for i, j in product(range(len(bases)), repeat=2):
        ratio = bases[i] / bases[j]
        if ratio <= 1:
            continue
        ds = sinhs[i] - sinhs[j]
        thermal = (ratio**steps - ratio**-steps)/2
        geom = sum(ratio**(steps-1-2*l) for l in range(steps))
        assert thermal/ds == geom/(bases[i]*bases[j] + 1/(bases[i]*bases[j]))
        weight = 4 * full[i] * full[j] * ds * thermal
        proposal = full[i]*full[j]*ratio**steps * (bases[i]**2 + bases[j]**-2)
        accepted += proposal * (1-ratio**-2) * (1-ratio**(-2*steps))
        wronskian += weight
        ordered.append((i, j, weight))
    assert wronskian == accepted > 0
    for multiplier in ([F(1)] * len(bases), sinhs,
                       [s-trial_mass for s in sinhs]):
        residual = []
        squared = []
        for s, d, e, x, b in zip(sinhs, fraction, electric, u, multiplier):
            residual.append(s*d - slope*(s-trial_mass) - gauge_shift*b)
            squared.append(sum((s*v - (slope*(s-trial_mass)+gauge_shift*b)*w)**2
                               for v, w in zip(e, x)))
        mean = second = 0
        for i, j, weight in ordered:
            secant = ((multiplier[j]*residual[i] - multiplier[i]*residual[j])
                      / (sinhs[i] - sinhs[j]))
            mean += weight * secant
            second += weight * secant**2
        def tilted(values, power):
            return sum(v*q**power for q, v in zip(bases, values))
        c = [a*r for a, r in zip(full, residual)]
        l = [a*b for a, b in zip(full, multiplier)]
        b2 = [a*b*b for a, b in zip(full, multiplier)]
        assert mean == 2*(tilted(c, steps)*tilted(l, -steps)
                          - tilted(c, -steps)*tilted(l, steps))
        def endpoint(k):
            power = steps - 2*k
            return tilted(squared, power)*tilted(b2, -power)
        trapezoid = sum((2 if k in (0, steps) else 4)*endpoint(k)
                        for k in range(steps+1))
        assert mean**2 <= second*wronskian
        assert second <= trapezoid <= 2*steps*(endpoint(0)+endpoint(steps))


if __name__ == '__main__':
    tests = 0
    for steps, mass, slope, shift in product((6, 7, 12, 13), (F(-1, 2592), F(0)),
                                              (F(-2, 3), F(1, 2)), (F(0), F(2, 5))):
        check(steps, mass, slope, shift)
        tests += 1
    print(f'{3*tests} exact midpoint second moments, mean factorizations and clock bounds')
    print(f'{tests} original Wronskian rejection normalizations')
