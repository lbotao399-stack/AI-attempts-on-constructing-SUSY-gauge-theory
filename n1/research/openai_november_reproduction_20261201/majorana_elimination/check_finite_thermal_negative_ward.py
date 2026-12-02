"""Enclose the complete finite periodic Maxwell × AP Wilson Ward sums."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from mpmath import iv


def thermal_ward(period, mass, return_rows=False, *, compact_holonomy=False, with_ratio_slope=False,
                 return_amplitudes=False):
    h = period // 3
    zero = iv.mpf(0)
    ivmass = iv.mpf(mass.numerator) / mass.denominator if isinstance(mass, F) else mass
    shifts = []
    for k in range(period // 2 + 1):
        if k == 0:
            shifts.append(zero)
        elif 2*k == period:
            shifts.append(iv.mpf(2))
        else:
            shifts.append(2 * iv.sin(iv.pi * k / period)**2)
    # Rows in each temporal spin are the full norm, its centered difference,
    # and the centered electric/full reading. The common N^-3 cancels in every output.
    sums = [[zero for _ in range(3)] for _ in range(2)]
    derivatives = [[zero for _ in range(3)] for _ in range(2)]
    for modes in combinations_with_replacement(range(len(shifts)), 3):
        mult = factorial(3) // prod(factorial(modes.count(k)) for k in set(modes))
        mult *= prod(1 if k == 0 or 2*k == period else 2 for k in modes)
        y = [shifts[k] for k in modes]
        spatial_sum = sum(y)
        a = 1 + ivmass + spatial_sum
        if modes == (0, 0, 0):
            # The two AP images combine analytically at m=0 on each spin.
            for idx, power in enumerate((h, period-h)):
                value = 3*a**(power-1)/(period*(1+a**period))
                log_slope = ((power-1) - period*a**period/(1+a**period))/a
                time_slope = (1 if idx == 0 else -1)*(a-1/a)/2
                mixed = (1 if idx == 0 else -1)*(1+1/a**2)/2
                # Compact ordered covariance after the color sum is 2/N on
                # reflected electric planes and 1/N on magnetic planes. A
                # magnetic bivector interchanges the two electric spin weights.
                electric_weight = iv.mpf(2)/3 if compact_holonomy else 1
                magnetic_weight = 1-electric_weight
                for target, weight, columns in ((idx, electric_weight, (0,1,2)),
                                                (1-idx, magnetic_weight, (0,1))):
                    for col in columns:
                        if col == 0:
                            sums[target][col] += weight*value
                            derivatives[target][col] += weight*value*log_slope
                        else:
                            sums[target][col] += weight*value*time_slope
                            derivatives[target][col] += weight*value*(log_slope*time_slope+mixed)
            continue
        # cosh(E)-1 avoids cancellation at both masses and near the thermal origin.
        offset = ((a-1)**2 + sum(v*(2-v) for v in y))/(2*a)
        sinh_f = iv.sqrt(offset*(2+offset))
        exp_f = 1 + offset + sinh_f
        spin = (a - 1 - offset)/sinh_f
        fermion = [exp_f**-h, exp_f**-(period-h)]
        normalization = mult / (2*a*(1+exp_f**-period))
        c = [1-v/2 for v in y]
        sinh_g = iv.sqrt(spatial_sum*(2+spatial_sum))
        exp_g = 1 + spatial_sum + sinh_g
        mag = sum(c[i]*c[j]*2*(y[i]+y[j]) for i, j in combinations(range(3), 2))
        elec = (1+spatial_sum/2)*sum(ci*2*(spatial_sum-v) for ci, v in zip(c, y))
        mixed = mag*sinh_g/sinh_f
        normalization /= 2*sinh_g*(1-exp_g**-period)
        branches = [(1, exp_g, elec, mag, mixed),
                    (-1, 1/exp_g, elec, mag, -mixed)]
        energy_slope = spin/a
        sinh_slope = (1+offset)*energy_slope
        spin_slope = (1 - sinh_f*energy_slope - spin*sinh_slope)/sinh_f
        for direction, time_weight in zip((1, -1), fermion):
            arc_length = h if direction == 1 else period-h
            log_slope = -1/a + (period/(1+exp_f**period)-arc_length)*energy_slope
            for photon, exp_clock, electric, magnetic, cross in branches:
                weight = normalization*time_weight*exp_g**-(h if photon == 1 else period-h)
                total_exp = (exp_f if direction == 1 else 1/exp_f)*exp_clock
                derivative = (1/total_exp-total_exp)/2
                time_mixed = -(total_exp+1/total_exp)*direction*energy_slope/2
                for idx, sigma in enumerate((1, -1)):
                    ee = electric*(1-direction*sigma*spin)
                    bb = magnetic*(1+direction*sigma*spin)
                    em = direction*cross
                    full = ee+bb+2*em
                    dee = -electric*direction*sigma*spin_slope
                    dbb = magnetic*direction*sigma*spin_slope
                    dem = -em*sinh_slope/sinh_f
                    dfull = dee+dbb+2*dem
                    dq = dee+dem
                    derivatives[idx][0] += weight*(log_slope*full+dfull)
                    derivatives[idx][1] += weight*((log_slope*derivative+time_mixed)*full+derivative*dfull)
                    derivatives[idx][2] += weight*((log_slope*derivative+time_mixed)*(ee+em)+derivative*dq)
                    sums[idx][0] += weight*full
                    sums[idx][1] += weight*derivative*full
                    sums[idx][2] += weight*derivative*(ee+em)
    plus, minus = sums
    assert plus[0] > 0 and minus[0] > 0
    if return_amplitudes:
        return sums
    scale = plus[0]*minus[0]
    num = (plus[1]*minus[2]-minus[1]*plus[2])/scale
    den = -(plus[0]*minus[2]+minus[0]*plus[2])/scale
    if return_rows:
        return [[r[1]/r[0], r[2]/r[0]] for r in sums]
    dp, dm = derivatives
    raw_slope = (dp[1]*minus[2]+plus[1]*dm[2]-dm[1]*plus[2]-minus[1]*dp[2])/scale
    result = (num, den, num/den, raw_slope)
    if with_ratio_slope:
        den_slope = -(dp[0]*minus[2]+plus[0]*dm[2]+dm[0]*plus[2]+minus[0]*dp[2])/scale
        return (*result, (raw_slope-result[2]*den_slope)/den)
    return result


def rational_enclosure(value, denominator):
    # Convert finite binary interval endpoints exactly, independent of string rendering.
    def scaled_floor(mpf_tuple):
        sign, mantissa, exponent, _ = mpf_tuple
        numerator = (-1 if sign else 1)*mantissa*denominator
        return numerator << exponent if exponent >= 0 else numerator // (1 << -exponent)
    left, right = value._mpi_
    return scaled_floor(left), scaled_floor(right)+1



def shift_coefficient(cutoff=22):
    denominator = iv.mpf(3)/2
    numerator = iv.mpf(0)
    for n in combinations_with_replacement(range(cutoff+1), 3):
        if n == (0, 0, 0):
            continue
        mult = factorial(3) // prod(factorial(n.count(k)) for k in set(n))
        mult *= 2**sum(k != 0 for k in n)
        z = 2*iv.pi*iv.sqrt(sum(k*k for k in n))
        weight = mult*2*z*(iv.exp(-2*z/3)+iv.exp(-4*z/3))/(1-iv.exp(-2*z))
        denominator += weight
        numerator += weight*(z**4+(2*iv.pi)**4*sum(k**4 for k in n))/8
    # At max-coordinate l the shell has <=26 l^2 points, 6l<=z<=11l.
    # Each tail-majorant ratio is <1/2 from the first omitted shell on.
    l = cutoff+1
    assert (iv.mpf(l+1)/l)**7*iv.exp(-4) < iv.mpf(1)/2
    d_tail = 2*26*88*l**3*iv.exp(-4*l)
    n_tail = 2*52*11**5*l**7*iv.exp(-4*l)
    return (numerator+iv.mpf([0, n_tail.b]))/(denominator+iv.mpf([0, d_tail.b]))


if __name__ == '__main__':
    iv.dps = 42
    coeff = rational_enclosure(shift_coefficient(), 10**8)
    assert coeff == (76894802667, 76894802668)
    print('10^8 times the critical shift coefficient:', coeff)
    for period in (36, 39, 42, 45):
        cap = iv.mpf([-1, 1])/2592
        _, den, _, slope = thermal_ward(period, cap)
        assert den > iv.mpf(19)/100 and slope > iv.mpf(18)/100
        bounds = []
        for mass in (F(-1, 2592), F(1, 2592)):
            num, den, ratio, _ = thermal_ward(period, mass)
            assert den > 0 and ((num > 0) if period == 36 or mass > 0 else (num < 0))
            bounds.append(rational_enclosure(ratio, 10**12))
        print(period, '10^12 times lower and upper endpoint masses:', bounds)
    rows = thermal_ward(36, F(-1, 2592), return_rows=True)
    det = rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
    frobenius = iv.sqrt(sum(v*v for row in rows for v in row))
    assert det > iv.mpf(31)/10**6 and frobenius < iv.mpf(41)/100
    assert det/frobenius > iv.mpf(3)/40000
    print('N=36 lower-side spin matrix: smallest singular value > 3/40000')
