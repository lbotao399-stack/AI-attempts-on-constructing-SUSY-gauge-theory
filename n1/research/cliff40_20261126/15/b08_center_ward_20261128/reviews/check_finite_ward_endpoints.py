"""Directed real-ball evaluation of the compact Ward rows. Requires python-flint 0.9.0."""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod

from flint import arb, arb_series, ctx


def geometry(period):
    """Cache the mass-independent entries of (4), (7), (8), (11)."""
    assert period >= 9 and period % 3 == 0
    t = period // 3
    cosine = [(arb(2*j)/period).cos_pi() for j in range(period//2+1)]
    modes = []
    total = 1  # spatial zero mode
    for labels in combinations_with_replacement(range(len(cosine)), 3):
        if labels == (0, 0, 0):
            continue
        multiplicity = 6 // prod(factorial(n) for n in Counter(labels).values())
        multiplicity *= 2**sum(j != 0 and 2*j != period for j in labels)
        total += multiplicity
        defects = [1-cosine[j] for j in labels]
        half_squares = [(1+cosine[j])/2 for j in labels]
        sine_squares = [d*(2-d) for d in defects]
        w = sum(defects)
        difference = sum(d*(w+d)*half_squares[j]
                         for i, d in enumerate(defects) for j in range(3) if i != j)
        magnetic = sum(s*half_squares[j] for i, s in enumerate(sine_squares)
                       for j in range(3) if i != j)
        cosh_b = 1+w
        sinh_b = (w*(2+w)).sqrt()
        near = 1/(cosh_b+sinh_b)**t
        far = near*near
        factor = 3*multiplicity/(period**3*sinh_b*(1-near*far))
        modes.append((w, w*w+sum(d*d for d in defects), sum(sine_squares),
                      difference, magnetic, cosh_b, sinh_b, near+far, near-far, factor))
    assert total == period**3
    return modes


def quotient(period, modes, mass):
    """(10)-(15), including the compact zero mode and both thermal images."""
    t = period // 3
    b = 1+mass
    near, far = b**(period-t-1), b**(t-1)
    divisor = 2*(b**period+1)
    temporal, scalar = (near+far)/divisor, (near-far)/divisor
    change = (b-1/b)/2
    d_temporal, d_scalar = -change*scalar, -change*temporal
    factor = arb(12)/period**4
    c1, c2 = -factor*scalar, 3*factor*temporal
    tau1, tau2 = 2*factor*d_temporal, -2*factor*d_scalar
    s1, s2 = -factor*d_temporal, 3*factor*d_scalar
    for (w, wilson, spatial, difference, magnetic, cosh_b, sinh_b,
         boson_sum, boson_diff, spatial_factor) in modes:
        b = 1+w+mass
        gap = ((w+mass)**2+spatial)/(2*b)
        cosh_f = 1+gap
        sinh_f = (gap*(2+gap)).sqrt()
        near = 1/(cosh_f+sinh_f)**t
        far = near*near
        factor = spatial_factor/(b*(1+near*far))
        fermion_sum, fermion_diff = near+far, near-far
        a = (wilson+2*mass*(1+w)+mass**2)/(2*b*sinh_f)
        r = sinh_b/sinh_f
        x, y = boson_sum*fermion_sum, boson_diff*fermion_diff
        z, mixed = boson_sum*fermion_diff, boson_diff*fermion_sum
        dx = sinh_b*cosh_f*mixed + cosh_b*sinh_f*z
        dy = sinh_b*cosh_f*z + cosh_b*sinh_f*mixed
        dz = sinh_b*cosh_f*y + cosh_b*sinh_f*x
        electric = difference+magnetic
        c1 -= factor*difference*a*z
        c2 += factor*((electric+magnetic)*x+2*magnetic*r*y)
        tau1 -= factor*(electric*dx+magnetic*r*dy)
        tau2 += factor*electric*a*dz
        s1 += factor*difference*dx
        s2 -= factor*(electric+magnetic)*a*dz
    numerator = s2*tau1-s1*tau2
    determinant = c1*tau2-c2*tau1
    assert (determinant[0] if isinstance(determinant, arb_series) else determinant) > 0
    return numerator/determinant


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every interval inequality is checked.")
    ctx.prec = 128
    cap = arb(1)/2592
    mass_jet = arb_series([(-cap).union(cap), 1], prec=2)
    brackets = {39: (-360841, -360840), 42: (-265249, -265248)}
    endpoint_bounds = {36: (119, 120), 39: (-26, -25), 42: (-122, -121)}
    for period in range(9, 43, 3):
        modes = geometry(period)
        endpoint = quotient(period, modes, -cap)
        if period <= 36:
            assert 10**6*endpoint > 119
        if period in endpoint_bounds:
            lower, upper = endpoint_bounds[period]
            assert lower < 10**6*endpoint < upper
            print(f"N={period}, m=-1/2592: {lower} < 10^6 m_W < {upper}")
        jet = quotient(period, modes, mass_jet)
        assert 49 < 50*jet[1] < 53
        print(f"N={period}, full mass cap: 49/50 < dm_W/dm < 53/50")
        if period in brackets:
            lower, upper = brackets[period]
            assert quotient(period, modes, arb(lower)/10**9) < 0
            assert quotient(period, modes, arb(upper)/10**9) > 0
            print(f"N={period}, unique simple zero: {lower} < 10^9 m < {upper}")


if __name__ == "__main__":
    main()
