"""Rational midpoint Grams, original divided differences and Wronskian proposals."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


def check_clock_shift(steps, bases, full, fraction, sinhs, ordered, wronskian):
    # With E = 2 log(base), a shift of one lattice step changes 2h by two.
    for displacement in (-1, 1):
        new_steps = steps - 2 * displacement
        multipliers = []
        twice_shifted = []
        midpoint = []
        denominator = []
        values = []
        new_wronskian = 0
        for i, j, weight in ordered:
            ratio = bases[i] / bases[j]
            image = ratio**new_steps - ratio**-new_steps
            factor = image / (ratio**steps - ratio**-steps)
            def clock_ratio(clock):
                return (ratio**clock - ratio**-clock) / (ratio**steps - ratio**-steps)
            second = clock_ratio(steps - 4*displacement)
            reflected = clock_ratio(2*abs(displacement))
            assert factor**2 == second + reflected**2
            multipliers.append(factor)
            twice_shifted.append(second)
            midpoint.append(reflected)
            gap = sinhs[i] - sinhs[j]
            denominator.append((sinhs[i]*fraction[i] - sinhs[j]*fraction[j]) / gap)
            values.append(sinhs[i] * sinhs[j] * (fraction[i] - fraction[j]) / gap)
            new_wronskian += 2 * full[i] * full[j] * gap * image
        weights = [weight for _, _, weight in ordered]
        assert sum(weights) == wronskian
        assert new_wronskian == sum(w * k for w, k in zip(weights, multipliers))
        # Center at the shifted clock to create an exact signed zero.
        center = sum(w*k*v for w,k,v in zip(weights, multipliers, values)) / new_wronskian
        centered = [v - center for v in values]
        assert sum(w*k*v for w,k,v in zip(weights, multipliers, centered)) == 0
        lower, upper = min(multipliers), max(multipliers)
        assert upper / lower <= (max(bases) / min(bases))**(2 * abs(displacement))
        margin = abs(sum(w*v for w,v in zip(weights, centered)))
        variation = sum(w*abs(v) for w,v in zip(weights, centered))
        assert (upper + lower)*margin <= (upper - lower)*variation

        def mean(data):
            return sum(w*y for w,y in zip(weights, data)) / wronskian
        def shifted(data):
            return sum(w*k*y for w,k,y in zip(weights, multipliers, data)) / new_wronskian
        chi = mean([k*k for k in multipliers]) / mean(multipliers)**2 - 1
        variance_image = mean([r*r for r in midpoint])
        assert mean(midpoint)**2 <= variance_image <= F(2, steps)*mean(midpoint)
        b = mean(twice_shifted) / mean(multipliers)**2
        cap = b / (1-F(2*displacement, new_steps)**2) - 1
        assert max(0, b-1) <= chi <= cap
        trial_mass = shifted(values) / shifted(denominator)
        for f in (values, denominator, [y-trial_mass*x for x,y in zip(denominator, values)]):
            variance = mean([v*v for v in f]) - mean(f)**2
            assert (shifted(f) - mean(f))**2 <= variance*chi
        variance = mean([v*v for v in values]) - mean(values)**2
        assert min(values) < 0 < max(values)
        assert mean(values) > 0 and mean(values)**2 > variance*cap and shifted(values) > 0

    # The doubled displacement can pass the midpoint while the target is disjoint.
    displacement = steps//3
    for i,j,_ in ordered:
        ratio = bases[i]/bases[j]
        def image(clock):
            return ratio**clock - ratio**-clock
        assert image(steps - 4*displacement) < 0
        assert image(steps-2*displacement)**2 == (image(steps) * image(steps-4*displacement)
                                                   + image(2*displacement)**2)


def check_generator_moments():
    def moment(i, j):
        # Equal mixture of independent unit-rate gamma shapes (5,4) and (4,5).
        def rising(shape, degree):
            return prod(range(shape, shape + degree))
        return F(rising(5,i)*rising(4,j) + rising(4,i)*rising(5,j), 2)

    mean = moment(2,0) - moment(1,1) + moment(0,2)
    fourth = moment(4,0) + moment(0,4)
    mixed = moment(3,1) + moment(1,3)
    square = moment(2,2)
    assert (mean, fourth, mixed, square) == (30, 2520, 1440, 600)
    variance = fourth - 2*mixed + 3*square - mean**2
    assert mean/6 == 5
    assert -(variance + mixed - 2*square)/480 == -F(13, 8)
    # Odd numerator correction integrated against the symmetric pair law.
    assert moment(4,1) - moment(1,4) + moment(2,3) - moment(3,2) == 0


def check_interpolation(steps, bases, full, fraction, sinhs, ordered, wronskian, electric_squared):
    early = sum((a + e)*(b**(3*steps-2) + b**(2-3*steps))
                for a,e,b in zip(full, electric_squared, bases))
    ratios = [bases[i]/bases[j] for i,j,_ in ordered]
    weights = [w/wronskian for _,_,w in ordered]
    def inner(left, right):
        return sum(w*x*y for w,x,y in zip(weights,left,right))
    one = [F(1)]*len(ordered)
    mark = [sinhs[i]*sinhs[j]*(fraction[i]-fraction[j])/(sinhs[i]-sinhs[j])
            for i,j,_ in ordered]
    def shift(r):
        return [(q**(steps-2*r)-q**(-steps+2*r))/(q**steps-q**-steps) for q in ratios]
    def raw(values, r):
        return wronskian*inner(values, shift(r))
    central = raw(mark, 0)
    distance = steps - 2
    for k in range(1,distance):
        denominator = comb(2*k,k)
        interpolant = sum(F((-1)**(r-1)*comb(2*k,k+r),denominator)
                          * (raw(mark,-r)+raw(mark,r)) for r in range(1,k+1))
        multiplier = [(q**2+q**-2-2)**k for q in ratios]
        assert central - interpolant == F((-1)**k,denominator)*wronskian*inner(mark,multiplier)
        maximum = F(distance-k,distance+k)**(distance-k) * F(2*k,distance+k)**(2*k)
        assert abs(central-interpolant) <= 8*early**2*maximum/denominator

    # The finite atomic fixture extends to every real clock, so repeated gaps
    # and dependent columns can also be tested at full rank.
    orthogonal = []
    for r in range(1,len(set(ratios))+2):
        col = [(q**(2*r)+q**(-2*r))/2 for q in ratios]
        assert inner(mark,col) == (raw(mark,-r)+raw(mark,r))/(2*wronskian)
        assert inner(one,col) == (raw(one,-r)+raw(one,r))/(2*wronskian)
        for p in orthogonal:
            coefficient = inner(col,p)/inner(p,p)
            col = [x-coefficient*y for x,y in zip(col,p)]
        if inner(col,col):
            orthogonal.append(col)
    assert len(orthogonal) == len(set(ratios))
    for rank in range(1,len(orthogonal)+1):
        span = orthogonal[:rank]
        estimated = sum(inner(one,p)*inner(mark,p)/inner(p,p) for p in span)
        loss = 1-sum(inner(one,p)**2/inner(p,p) for p in span)
        remainder = inner(mark,mark)-sum(inner(mark,p)**2/inner(p,p) for p in span)
        assert (inner(one,mark)-estimated)**2 <= loss*remainder
    assert loss == 0 and estimated == inner(one,mark)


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
    # After centering the electric fraction at 1/2, the absolute first moments
    # lose the energy divisor before summing over all independent orientations.
    centered = [d-F(1, 2) for d in fraction]
    absolute_den = absolute_num = 0
    for i, j, weight in ordered:
        si, sj = sinhs[i], sinhs[j]
        absolute_den += weight * abs((si*centered[i]-sj*centered[j])/(si-sj))
        absolute_num += weight * abs(si*sj*(centered[i]-centered[j])/(si-sj))
    def sums(power):
        weights = [a*q**power for a,q in zip(full,bases,strict=True)]
        return (sum(weights), sum(w*abs(s) for w,s in zip(weights,sinhs,strict=True)),
                sum(w*abs(s*r) for w,s,r in zip(weights,sinhs,centered,strict=True)))
    first, last = sums(steps), sums(-steps)
    assert absolute_den <= 2*(first[2]*last[0]+first[0]*last[2])
    assert absolute_num <= 2*(first[2]*last[1]+first[1]*last[2])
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
    electric_squared = [sum(k*k for k in point) for point in electric]
    return (bases, full, fraction, sinhs, ordered, wronskian), electric_squared


if __name__ == '__main__':
    check_generator_moments()
    # Moments of a unit-rate gamma law of shape 4 and a Beta(4,4) fraction.
    correction = F(2*4*5*6, 8*80)
    absolute = F(9*10*11, 80) * F(280, 5*4**5)
    assert correction == F(3, 8) and absolute == F(693, 1024)
    tests = 0
    clocks = (6, 7, 12, 13)
    for steps in clocks:
        for mass, slope, shift in product((F(-1, 2592), F(0)), (F(-2, 3), F(1, 2)),
                                           (F(0), F(2, 5))):
            pair_data, electric_squared = check(steps, mass, slope, shift)
            tests += 1
        check_clock_shift(steps, *pair_data)
        check_interpolation(steps, *pair_data, electric_squared)
    print(f'{3*tests} exact midpoint second moments, mean factorizations and clock bounds')
    print(f'{tests} original Wronskian rejection normalizations')
    print(f'{2*len(clocks)} distinct exact clock reweightings and signed zero inequalities')
    print('Generator moment coefficients: 5, -13/8; fifth-order odd moment: 0')
    print('Signed clock interpolation and orthogonal projections passed on four thermal periods')
