"""Check the Majorana pressure coefficient against coordinate-space Wilson matrices."""
from itertools import product
from math import comb

import sympy as sp


pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
gamma = [sp.kronecker_product(pauli[0], g) for g in pauli]
gamma.append(sp.kronecker_product(pauli[1], sp.eye(2)))
identity = sp.eye(4)
lengths = (2, 2, 1, 1)
sites = list(product(*(range(n) for n in lengths)))
volume = len(sites)


def shifts():
    result = []
    for mu, n in enumerate(lengths):
        shift = sp.zeros(volume)
        for i, x in enumerate(sites):
            y = list(x)
            y[mu] = (x[mu] + 1) % n
            shift[i, sites.index(tuple(y))] = -1 if mu == 0 and y[mu] == 0 else 1
        result.append(shift)
    return result


def kronecker(a, b):
    return sp.kronecker_product(a, b)


def momentum_spin(p, mass):
    scalar = mass + sum(1 - sp.cos(q) for q in p)
    vector = sum((g * sp.sin(q) for g, q in zip(gamma, p)), sp.zeros(4))
    denominator = scalar**2 + sum(sp.sin(q)**2 for q in p)
    return (scalar * identity - sp.I * vector) / denominator


def fourier_coefficient(mass, mu, k):
    result = 0
    for frequency in sites:
        p = [sp.pi * (2 * j + int(i == 0)) / n
             for i, (j, n) in enumerate(zip(frequency, lengths))]
        q = [v + w for v, w in zip(p, k)]
        middle = p[mu] + k[mu] / 2
        vertex = gamma[mu] * sp.cos(middle) - sp.I * identity * sp.sin(middle)
        second = identity * sp.cos(p[mu]) - sp.I * gamma[mu] * sp.sin(p[mu])
        s = momentum_spin(p, mass)
        result += (s * second + s * vertex * momentum_spin(q, mass) * vertex).trace()
    return sp.simplify(2 * result / volume)  # one Pauli direction


def check_matrices(mass):
    hops = shifts()
    projectors = [((identity - g) / 2, (identity + g) / 2) for g in gamma]
    flat = (4 + mass) * sp.eye(4 * volume)
    for shift, (minus, plus) in zip(hops, projectors):
        flat -= kronecker(shift, minus) + kronecker(shift.T, plus)
    inverse = flat.inv()
    count = 0
    for mu, (shift, (minus, plus)) in enumerate(zip(hops, projectors)):
        for freq in sites:
            k = [2 * sp.pi * j / n for j, n in zip(freq, lengths)]
            wave = sp.diag(*[(-1)**sum(x * y for x, y in zip(site, freq)) for site in sites])
            # Two conjugate charged adjoint sectors have charges +2 and -2.
            # After taking one Majorana half trace, use the real part of one sector.
            first = 2 * sp.I * (-kronecker(wave * shift, minus) + kronecker(shift.T * wave, plus))
            second = 4 * (kronecker(shift, minus) + kronecker(shift.T, plus))
            direct = sp.simplify(sp.re((inverse * second - (inverse * first)**2).trace()) / (2 * volume))
            assert direct == fourier_coefficient(mass, mu, k)
            if mu == 0:
                assert direct <= 0
            count += 1
    # Independently reconstruct the one-link determinant from five exact values.
    # Each hop has spin rank two, so z^2 det D(z) has degree at most four.
    shift, (minus, plus) = hops[0], projectors[0]
    at_origin = sp.diag(1, 0, 0, 0)
    forward = kronecker(at_origin * shift, minus)
    reverse = kronecker(shift.T * at_origin, plus)
    z = sp.Symbol('z')
    def ratio(value):
        modified = flat - (value - 1) * forward - (1 / value - 1) * reverse
        return sp.factor(modified.det() / flat.det())
    grid = list(map(sp.Integer, range(1, 6)))
    polynomial = sp.interpolate([(v, v**2 * ratio(v)) for v in grid], z)
    det_ratio = polynomial / z**2
    assert sp.simplify(det_ratio.subs(z, 6) - ratio(sp.Integer(6))) == 0
    first = sp.diff(det_ratio, z).subs(z, 1)
    second = sp.diff(det_ratio, z, 2).subs(z, 1) - first**2
    coefficient = -2 * (first + second)  # z = exp(2 i epsilon)
    h = (inverse * forward).trace() / 2
    assert sp.simplify(coefficient - 8 * h * (1 + h)) == 0
    assert -1 < h < 0
    return count


def check_moments():
    x = sp.symbols('x:3')
    c = sp.Symbol('C')
    sine_sq = 3 - sum(v**2 for v in x)
    delta = ((c - sum(x))**2 + sine_sq - 1)**2 + 4 * sine_sq
    def average(poly):
        return sp.expand(sum(coeff * sp.prod(
            sp.Rational(comb(j, j // 2), 2**j) if j % 2 == 0 else 0 for j in powers
        ) for powers, coeff in sp.Poly(poly, *x).terms()))
    assert average(sine_sq) == sp.Rational(3, 2)
    assert sp.expand(average(sine_sq * delta) - sp.Rational(3, 2) * (c**4 + 9 * c**2 + 13)) == 0
    assert 4**4 + 9 * 4**2 + 13 == 413
    endpoint = 4 + sp.Rational(1, 2592)
    assert endpoint**4 + 9 * endpoint**2 + 13 < 414
    for j in range(3):
        generator = sp.Matrix(3, 3, lambda a, b: 2 * sp.LeviCivita(j, b, a))
        assert (generator**2).trace() == -8


def check_mass_insertions():
    # Two independent skew pairs on each history have one common dynamical sea mass.
    u = sp.Symbol('u', positive=True)
    weights = (2, 3, 5)
    masses = ((1, 2), (3, 4), (2, 5))
    vacua = [(u + x) * (u + y) for x, y in masses]
    partition = sum(w * v for w, v in zip(weights, vacua))
    laws = [w * v / partition for w, v in zip(weights, vacua)]
    first = [sp.diff(sp.log(v), u) for v in vacua]
    mean = sum(q * r for q, r in zip(laws, first))
    assert sp.cancel(sp.diff(sp.log(partition), u) - mean) == 0
    for j in range(1, 5):
        for v, pair in zip(vacua, masses):
            loop = (-1)**(j - 1) * sp.factorial(j - 1) * sum((u + x)**(-j) for x in pair)
            assert sp.cancel(sp.diff(sp.log(v), u, j) - loop) == 0
    same_loop = sum(q * sp.diff(r, u) for q, r in zip(laws, first))
    variance = sum(q * (r - mean)**2 for q, r in zip(laws, first))
    assert sp.cancel(sp.diff(mean, u) - same_loop - variance) == 0
    assert all(variance.subs(u, at) > 0 for at in (sp.Rational(1, 2592), sp.Rational(1, 5184)))


if __name__ == '__main__':
    check_moments()
    check_mass_insertions()
    # L1 cost for the normalized signed vacuum in terms of its absolute partition.
    for excess in (0, 1, 5, 37):
        positive, negative = 41 + excess, excess
        signed, absolute = positive - negative, positive + negative
        ratio = sp.Rational(absolute, signed)
        cost = (positive * abs(ratio - 1) + negative * (ratio + 1)) / absolute
        assert cost == ratio - 1 / ratio
    # Three-factor Young at the borderline of the differentiated lattice bubble.
    assert sum(1 / q for q in (sp.Rational(5, 4), sp.Rational(5, 3), sp.Rational(5, 3))) == 2
    assert 3 * sp.Rational(5, 4) < 4 and 2 * sp.Rational(5, 3) < 4
    results = [check_matrices(m) for m in (-sp.Rational(1, 2592), sp.Rational(1, 2592))]
    print(sum(results), 'exact coordinate/Fourier Hessians on a thermal four-site fixture')
    print('both one-link determinants, color traces, pressure bound and dynamical two-loop identity passed')
