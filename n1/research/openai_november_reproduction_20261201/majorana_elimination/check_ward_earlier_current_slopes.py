"""Certify the period-90 signed numerator test on the original one-history currents."""
from fractions import Fraction
from math import comb

from flint import arb, ctx

from check_ward_clock_strip import reference_rows


# Row-independent coefficients. The exact replay uses only these integers.
weights = {13: 214, 14: -3587, 16: 152561, 17: -511283, 19: 1387462,
           22: -5625656, 25: 26651668, 27: -74683854, 28: 62632561}
period, early, target = 90, 11, 30


def polynomial_bound(parity):
    """Enclose the signed-energy kernel residual for every 0 <= q <= 1."""
    length = period - 2*early
    power = [Fraction(0)]*(length+1)
    terms = {j: -Fraction(c, 10**7) for j, c in weights.items()}
    terms[target] = Fraction(1)
    for clock, mark in terms.items():
        lag = clock - early
        for exponent, coefficient in ((lag, mark), (length-lag, parity*mark)):
            power[exponent-1] += coefficient/2
            power[exponent+1] -= coefficient/2

    bernstein = [
        sum(a*Fraction(comb(k, i), comb(length, i)) for i, a in enumerate(power[:k+1]) if a)
        for k in range(length+1)
    ]
    pieces = [bernstein]
    for _ in range(4):
        halves = []
        for row in pieces:
            left, right = [row[0]], [row[-1]]
            while len(row) > 1:
                row = [(a+b)/2 for a, b in zip(row, row[1:])]
                left.append(row[0])
                right.append(row[-1])
            halves.extend((left, list(reversed(right))))
        pieces = halves
    return max(abs(b) for row in pieces for b in row)


def check_uniform_transport():
    b = Fraction(2591, 2592)
    signal = (1/b-b)*b**4032/2
    assert signal > Fraction(1,12500)
    assert Fraction(128,7*4031**2) < signal/64
    assert Fraction(416,7*4031**2) < signal/20
    assert 1/(4095*Fraction(163,60)*signal) < Fraction(9,8)
    assert 4*Fraction(9,8)/500 < (Fraction(1,10)-Fraction(1,500))**2
    assert Fraction(1,5)-2*Fraction(1,20) == Fraction(1,10)
    last = 4_000_000+4095
    assert 2/(Fraction(163,60)*last*signal) < Fraction(1,400)
    assert (Fraction(416,7*4031**2) + Fraction(416,7*last**2)) < signal/20
    assert Fraction(1,512)+Fraction(3,32)+Fraction(13,3200) < Fraction(1,10)
    h = 2048
    assert Fraction(4,9) < b**h < Fraction(1,2)
    assert Fraction(4,9)*(1-Fraction(4,9)) > Fraction(2,9)
    assert Fraction(1,3)*(1-Fraction(1,3)) == Fraction(2,9)
    assert h/(32*Fraction(8,3)*(4*h-1)) < Fraction(1,324)
    assert (Fraction(1,9)-Fraction(1,18))**2 == Fraction(1,324)
    assert Fraction(1,81)-Fraction(1,324) == Fraction(1,108)
    reflected = h/(Fraction(8,3)*(2**22+4*h-1))
    assert Fraction(1,324)-Fraction(33,4)*reflected >= Fraction(1,648)
    assert Fraction(1,108)-4*reflected >= Fraction(1,128)
    assert Fraction(2,648*128) == Fraction(1,41472)
    small = Fraction(1, 2**16)
    late = 2**28
    assert Fraction(4*h,late+8*h) < Fraction(1,18) and 4/small == 2**18
    assert 4*(4*h)/(Fraction(8,3)*(late+4*h)) < Fraction(1,20000)
    assert Fraction(2,9)+Fraction(1,20000) < Fraction(12,25)**2
    assert 2*small < Fraction(1,128)**2
    assert (Fraction(1,9)-Fraction(1,128))**2 > Fraction(1,100)
    assert (Fraction(12,25)+Fraction(1,128))**2 < Fraction(1,4)
    assert h/(Fraction(27,10)*(4*h-1)) < Fraction(3,32)
    assert Fraction(3,32*256)+8*h/(Fraction(8,3)*(late+4*h-1)) < Fraction(1,2500)
    assert Fraction(1,81)-Fraction(1,2500) > Fraction(1,84)
    assert Fraction(1,8400)-Fraction(1,10000) == Fraction(1,52500)
    assert (Fraction(3,32)*(1+small)+Fraction(2,2500))/4 < Fraction(1,42)
    assert Fraction(21,41472*h) == Fraction(7,13824*h)
    for electric in (Fraction(1), Fraction(2)):
        assert 2/(3*electric+2) >= Fraction(1,4)
        fraction = electric/(2*electric+1)
        assert Fraction(1,3) <= fraction <= Fraction(2,5)
        assert 0 <= 3*fraction-1 <= Fraction(1,5)
        assert Fraction(3,5) <= 1-fraction <= Fraction(2,3)
    upper = (-(Fraction(3,10)-Fraction(1,64))*(Fraction(27,50)-Fraction(1,20))
             +(Fraction(11,25)+Fraction(1,64))*(Fraction(11,50)+Fraction(1,20)))
    assert upper == -Fraction(653,40000)


def replay():
    ctx.prec = 256
    reference = reference_rows(period)
    early_norm = reference[early][1]+reference[early][6]
    slope_bounds = []
    costs = {parity: polynomial_bound(parity) for parity in (-1, 1)}
    assert costs[-1] < Fraction(13608, 10**9) and costs[1] < Fraction(939, 10**9)
    for column, parity in ((2, -1), (3, 1), (4, -1), (5, 1)):
        estimate, price = arb(0), arb(0)
        for clock, numerator in weights.items():
            value = (reference[clock+1][column]-reference[clock-1][column])/(2*early_norm)
            term = numerator*value/10**7
            estimate += term
            price += abs(term)
        residual = costs[parity]
        allowance = arb(residual.numerator)/residual.denominator
        allowance *= arb(1)/2 if column < 4 else arb(13)/8
        compact = (reference[target+1][column]-reference[target-1][column])/(2*early_norm)
        assert abs(estimate-compact) < allowance
        radius = allowance+price/50
        slope_bounds.append(((estimate-radius).lower(), (estimate+radius).upper()))
    first = [a*b for a in slope_bounds[0] for b in slope_bounds[3]]
    second = [a*b for a in slope_bounds[1] for b in slope_bounds[2]]
    upper = max(x.upper() for x in first)-min(x.lower() for x in second)
    lower = min(x.lower() for x in first)-max(x.upper() for x in second)
    for parity in (-1, 1):
        r = costs[parity]
        print('kernel', parity, (arb(r.numerator)/r.denominator).str(14))
    print('normalized slope enclosures', [(lo.str(10), hi.str(10)) for lo, hi in slope_bounds])
    print('normalized numerator', lower.str(14), upper.str(14))
    assert upper < -arb(17)/10**11


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_uniform_transport()
    replay()
