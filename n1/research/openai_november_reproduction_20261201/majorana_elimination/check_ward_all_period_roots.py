"""Enclose the compact Ward zero and its regularity for every 3|N >= 39 (python-flint 0.9)."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from flint import arb, ctx


def rational(number):
    value = Fraction(number)
    return arb(value.numerator)/value.denominator


def box(lo, hi):
    return rational(lo).union(rational(hi))


def square(x):
    return (x*x).nonnegative_part()


def asinhc(x):
    # asinh(x)/x is decreasing on the positive real axis.
    def value(endpoint):
        return arb(1) if endpoint <= 0 else endpoint.asinh()/endpoint
    return value(x.upper()).union(value(x.lower()))


@lru_cache(None)
def modes(cutoff, period):
    out = []
    for key in combinations_with_replacement(range(cutoff+1), 3):
        if key == (0,0,0):
            continue
        count = factorial(3)//prod(factorial(key.count(v)) for v in set(key))
        count *= prod(1 if v==0 or 2*v==period else 2 for v in key)
        out.append((key,count))
    return out


def determinants(lower_h, upper_h, sector, period=None, *, derivative=False, fourth_power=False, ratio_slope=False, spectator=False):
    """Evaluate the divided pole sums. sector is a mass fraction, or N^4 m in fourth-power mode."""
    assert not spectator or fourth_power
    h = box(lower_h, upper_h)
    hh = (h*h).nonnegative_part()
    # end = N/(2592+N), the absolute scaled endpoint mass.
    end = 1/(1+2592*h)
    if ratio_slope:
        assert derivative and not fourth_power
        lam = box(-840,-760)*h*hh
    elif fourth_power:
        assert not derivative
        if isinstance(sector, tuple):
            sector = box(*sector)
        else:
            sector = rational(sector)
        lam = sector*h*hh
    else:
        lam = end*(box(*sector) if isinstance(sector,tuple) else sector)
    m = h*lam
    a = 1+m
    err = (m*m/(3*(1-abs(m)))).abs_upper()
    rho = lam*(1-m/2+arb(0,err))
    # A common positive factor is immaterial; do not rescale the exponent.
    vf = (rho/3).exp()/(a*(1+rho.exp()))
    vr = (2*rho/3).exp()/(a*(1+rho.exp()))
    sm = lam*(2+m)/(2*a)
    # Even and odd halves of p, N times the full slope d and mixed slope x.
    p0, p1 = 3*(vf+vr)/2, (vf-vr)/2
    d0, d1 = 3*sm*(vf-vr)/2, sm*(vf+vr)/2
    x0, x1 = sm*(vf-vr), sm*(vf+vr)
    if derivative:
        occupation = rho.exp()/(1+rho.exp())
        vf_prime = vf*(rational(Fraction(1,3))-h-occupation)/a
        vr_prime = vr*(rational(Fraction(2,3))-h-occupation)/a
        sm_prime = (1+1/a**2)/2
        p0_prime, p1_prime = 3*(vf_prime+vr_prime)/2, (vf_prime-vr_prime)/2
        x0_prime = sm_prime*(vf-vr)+sm*(vf_prime-vr_prime)
        x1_prime = sm_prime*(vf+vr)+sm*(vf_prime+vr_prime)
        d0_prime, d1_prime = 3*x0_prime/2, x1_prime/2
    if fourth_power:
        # Divide only the odd centered rows by h^3 before assembling P.
        sm_scaled = sector*(2+m)/(2*a)
        x1 = sm_scaled*(vf+vr)
        d1 = x1/2
    if spectator:
        magnetic_norm = (vf+vr)/2
        forward_difference = -vf*(sector/3)*(1-m/2+arb(0,err))*arb(1).union((rho/3).exp())
        full_odd_scaled = forward_difference/2
        magnetic_odd_scaled = -forward_difference/2
        zero_difference = sm_scaled*forward_difference
        b_minus_cross = zero_difference*hh*hh/2
        even_split = 3*zero_difference*hh/2
        magnetic_diagonal = sm*(vf-vr)/2
        mixed_derivative = arb(0)
    limit = 42 if fourth_power else 24
    cut = min(limit,period//2) if period else limit
    values = []
    for j in range(cut+1):
        angle = arb.pi()*j
        left, right = (angle*rational(lower_h)).sinc(), (angle*rational(upper_h)).sinc()
        values.append(2*(angle*left.union(right))**2)
    entries = modes(cut,period)
    assert sum(count for _,count in entries) == (period**3 if period and period//2 <= cut else (2*cut+1)**3)-1
    for key, count in entries:
        y = [values[v] for v in key]
        w = sum(y)
        link = a + hh*w
        offset = ((lam*lam).nonnegative_part()/2+a*w+hh*(y[0]*y[1]+y[0]*y[2]+y[1]*y[2]))/link
        sf, sg = (offset*(2+hh*offset)).sqrt(), (w*(2+hh*w)).sqrt()
        ef, eg = (2*offset).sqrt(), (2*w).sqrt()
        ef *= asinhc(h*ef/2)
        eg *= asinhc(h*eg/2)
        spin = (lam*(2+m+2*hh*w)+h*hh*(w*w+sum(v*v for v in y)))/(2*link*sf)
        odd_spin = ((sector*(2+m+2*hh*w)+w*w+sum(v*v for v in y))/(2*link*sf)
                    if fourth_power else spin)
        c = [1-hh*v/2 for v in y]
        e = (1+hh*w/2)*sum(2*c[i]*(y[j]+y[k]) for i,j,k in ((0,1,2),(1,0,2),(2,0,1)))
        b = sum(2*c[i]*c[j]*(y[i]+y[j]) for i,j in combinations(range(3),2))
        e_minus_b = sum(c[i]*y[j]*(y[j]+w) for i in range(3) for j in range(3) if j != i)
        be = -hh*e_minus_b
        cross = b*sg/sf
        alpha, beta = sf*(1+hh*w), sg*(1+hh*offset)
        u, v = (-ef/3).exp(), (-eg/3).exp()
        pole = count*u*v/(4*link*sg*(1+u**3)*(1-v**3))
        all_arcs, f, g, fg = (1+u)*(1+v), (1-u)*(1+v), (1+u)*(1-v), (1-u)*(1-v)
        du, dv, even = alpha*f+beta*g, alpha*g+beta*f, alpha*all_arcs+beta*fg
        if spectator:
            magnetic_norm += pole*(b*all_arcs+cross*fg)
            full_odd_scaled += pole*odd_spin*be*f
            magnetic_odd_scaled += pole*odd_spin*b*f
            magnetic_diagonal -= pole*b*du
            mixed_derivative -= pole*cross*dv
            # Remove the two powers of h² lost in the even projected determinant.
            # Physical pole lower bounds also hold on each admitted discrete grid.
            shell = key[-1]
            denom = (2*link*(alpha+beta)).max(rational(Fraction(87*shell, 10)))
            jdisp = ((hh*hh*square(sector)-w*w-sum(vv*vv for vv in y))
                     * (2+hh*(offset+w))/denom)
            clock_split = 2*square(jdisp)*asinhc(abs(h*hh*jdisp))*u.union(v)/3
            if e+b+2*cross > 0:
                polysum = sum(y[i]*y[j]*square(y[i]-y[j]) for i,j in combinations(range(3),2))
                sf_squared = (sf*sf).max(rational(Fraction(16*shell**2, 9)))
                detgram = b*((1+hh*w/2)*polysum/sf_squared+hh*e*square(odd_spin))
                gram_split = (square(e_minus_b)+4*detgram)/(e+b+2*cross)
            else:
                # Includes Nyquist modes with vanishing electric and magnetic marks.
                assert lower_h > 0
                gram_split = (e+b-2*cross)/(hh*hh)
            b_minus_cross -= pole*((hh*gram_split-e_minus_b)*du/2+hh*cross*clock_split)
            even_split -= pole*(gram_split*du+2*cross*clock_split)
        p0 += pole*((e+b)*all_arcs+2*cross*fg)
        p1 += pole*spin*be*f
        d0 -= pole*((e+b)*du+2*cross*dv)
        d1 -= pole*odd_spin*be*even
        x0 -= pole*(e*du+cross*dv)
        x1 += pole*odd_spin*e*even
        if derivative:
            # Differentiate in lambda=Nm, holding the period fixed.
            ef_prime = spin/link
            cf, cg = 1+hh*offset,1+hh*w
            sf_prime = cf*ef_prime
            spin_prime = (1-h*sf*ef_prime-spin*sf_prime)/sf
            cross_prime = -cross*sf_prime/sf
            alpha_prime, beta_prime = sf_prime*cg, sg*hh*sf*ef_prime
            u_prime = -u*ef_prime/3
            log_pole_prime = -h/link + ef_prime*(u**3/(1+u**3)-rational(Fraction(1,3)))
            all_prime, f_prime = u_prime*(1+v), -u_prime*(1+v)
            g_prime, fg_prime = u_prime*(1-v), -u_prime*(1-v)
            du_prime = alpha_prime*f+alpha*f_prime+beta_prime*g+beta*g_prime
            dv_prime = alpha_prime*g+alpha*g_prime+beta_prime*f+beta*f_prime
            even_prime = alpha_prime*all_arcs+alpha*all_prime+beta_prime*fg+beta*fg_prime
            # Include the common weight derivative in each product rule.
            if ratio_slope:
                p0_prime += pole*((e+b)*(all_prime+log_pole_prime*all_arcs)
                                  +2*(cross_prime*fg+cross*(fg_prime+log_pole_prime*fg)))
                p1_prime += pole*be*(spin_prime*f+spin*(f_prime+log_pole_prime*f))
            du_prime += log_pole_prime*du
            dv_prime += log_pole_prime*dv
            even_prime += log_pole_prime*even
            d0_prime -= pole*((e+b)*du_prime+2*(cross_prime*dv+cross*dv_prime))
            d1_prime -= pole*be*(spin_prime*even+spin*even_prime)
            x0_prime -= pole*(e*du_prime+cross_prime*dv+cross*dv_prime)
            x1_prime += pole*e*(spin_prime*even+spin*even_prime)
    if period is None or period//2 > cut:
        l = cut+1
        # At h=0 both mode energies equal 2π times the spatial radius.
        decay = arb(4) if upper_h == 0 else rational(Fraction(29,18))
        ratio = (arb(l+1)/l)**4*(-decay).exp()
        assert ratio < 1
        tail = arb(0,(500000000*l**4*(-l*decay).exp()/(1-ratio)).upper())
        p0,p1,d0,x0 = [v+tail for v in (p0,p1,d0,x0)]
        if spectator:
            magnetic_norm += tail
            magnetic_diagonal += tail
            mixed_derivative += tail
            # Factored even slope and magnetic-minus-cross slope (cutoff 42).
            assert l == 43
            def shell_tail(coefficient, power, decay):
                ratio = (arb(l+1)/l)**power*(-decay).exp()
                assert ratio < 1
                return coefficient*l**power*(-l*decay).exp()/(1-ratio)
            even_tail = (shell_tail(2*10**12, 8, decay)
                         + shell_tail(2*10**12, 9, decay+(2 if upper_h == 0 else rational(Fraction(4,9)))))
            split_tail = even_tail/(8*l*l)+shell_tail(3*10**7, 6, decay)
            assert even_tail < rational(Fraction(3,100000))
            assert split_tail < rational(Fraction(2,10**9))
            b_minus_cross += arb(0,split_tail.upper())
            even_split += arb(0,even_tail.upper())
        odd_tail = tail
        if fourth_power:
            ratio = (arb(l+1)/l)**7*(-decay).exp()
            assert ratio < 1
            odd_tail = arb(0,(2*10**12*l**7*(-l*decay).exp()/(1-ratio)).upper())
        d1,x1 = d1+odd_tail,x1+odd_tail
        if spectator:
            full_odd_scaled += odd_tail
            magnetic_odd_scaled += odd_tail
        if derivative:
            d0_prime,d1_prime,x0_prime,x1_prime = [v+tail for v in (d0_prime,d1_prime,x0_prime,x1_prime)]
            if ratio_slope:
                p0_prime,p1_prime = p0_prime+tail,p1_prime+tail
    if spectator:
        # d1 and x1 already include the fourth-power rescaling of the odd rows.
        unscaled_x1 = h*hh*x1
        denominator = p1*unscaled_x1-p0*x0
        assert denominator > 0 and x0 < 0
        fitted_mass = (d1*x0-d0*x1)/denominator
        assert d0+fitted_mass*p1*h*hh < 0
        ratio = x0/(d0+fitted_mass*p1*h*hh)
        residual = 12*(d1*(1-ratio)+fitted_mass*(magnetic_norm-p0*ratio))
        mixing_ratio = unscaled_x1/x0
        magnetic_share = magnetic_norm/(p0-p1*mixing_ratio)
        magnetic_first = 12*((magnetic_diagonal*even_split-square(b_minus_cross))/x0
                             +fitted_mass*hh*(magnetic_odd_scaled-full_odd_scaled*mixed_derivative/x0))
        first_share = ((mixed_derivative-h*hh*magnetic_odd_scaled*unscaled_x1/p0)
                       / (x0-p1*unscaled_x1/p0))
        return residual, magnetic_share, -magnetic_share*mixing_ratio, magnetic_first, first_share
    if fourth_power:
        return d1*x0-d0*x1
    denominator = p1*x1-p0*x0
    if derivative:
        slope = d1_prime*x0+d1*x0_prime-d0_prime*x1-d0*x1_prime
        if ratio_slope:
            change = p1_prime*x1+p1*x1_prime-p0_prime*x0-p0*x0_prime
            return (slope-(d1*x0-d0*x1)*change/denominator)/denominator
        return slope, denominator
    # With the source's common spin/color factor suppressed, N^10 P/4 and N^9 delta_hat/4.
    return d1*x0-d0*x1, p1*x1-p0*x0


def periods(stops, cut):
    low = 39
    for high in stops:
        full_period = low if high == low and low <= 2*cut else None
        assert full_period or low > 2*cut
        yield Fraction(1,high) if high else 0, Fraction(1,low), full_period
        if high is not None:
            assert high % 3 == 0 and high >= low
            low = high+3
    assert stops[-1] is None


def verify():
    ctx.prec = 96
    regular = (39,42,45,48,57,63,75,87,99,126,150,201,405,813,1629,3261,
               6525,13053,26109,52221,82941,None)
    for lo,hi,n in periods(regular,24):
        left,_ = determinants(lo,hi,-1,n)
        right,_ = determinants(lo,hi,1,n)
        assert left < -rational(Fraction(1,25)) and right > 1
        for j in range(-4,4):
            mass = Fraction(j,4),Fraction(j+1,4)
            slope,denominator = determinants(lo,hi,mass,n,derivative=True)
            assert slope > 25 and denominator > 45 and denominator < 58
    print('22 inverse-period cells, 176 mass cells: both broad endpoint signs, positive denominator and slope')
    critical = (*range(39,85,3),96,108,129,150,171,216,258,345,693,1389,2781,4998,None)
    for lo,hi,n in periods(critical,42):
        left = determinants(lo,hi,-840,n,fourth_power=True)
        right = determinants(lo,hi,-760,n,fourth_power=True)
        assert left < -300 and right > 380
    print('29 inverse-period cells: N^13 P/4 below -300 or above 380 at N^4 m=-840 or -760')
    # At the first period the full admissible cap has |N^4 m| <= 648.
    def check_spectator(lo, hi, n, mass_band, mixing_bound):
        residual, share, leakage, magnetic_first, first_share = determinants(
            lo,hi,mass_band,n,fourth_power=True,spectator=True)
        assert -18000 < magnetic_first and magnetic_first < -9000
        assert rational(Fraction(49,100)) < first_share and first_share < rational(Fraction(51,100))
        assert -2450 < residual and residual < -2130
        assert rational(Fraction(42,100)) < share and share < rational(Fraction(44,100))
        assert abs(leakage) < rational(mixing_bound)

    assert Fraction(36**4,2592) == 648
    for mu in range(-648,648,8):
        check_spectator(Fraction(1,36),Fraction(1,36),36,(mu,mu+8),Fraction(1,500))
    for lo,hi,n in periods(critical,42):
        for mu in range(-840,-760,10):
            check_spectator(lo,hi,n,(mu,mu+10),Fraction(1,10000))
    assert Fraction(51,100)+Fraction(18000,36*2125) < Fraction(3,4)
    limit = determinants(0,0,(-840,-760),fourth_power=True,spectator=True)[3]
    assert rational(Fraction(-10182542098,10**6)) < limit < rational(Fraction(-10182542097,10**6))
    print('162 first-period and 232 later mass cells: six-reading minimax bounds and ordered scalar limit')
    slopes = (39,42,45,48,51,54,57,60,63,66,69,72,75,81,87,93,99,108,114,126,
              150,177,201,303,405,813,1629,3261,6525,13053,26109,52221,82941,None)
    for lo,hi,n in periods(slopes,24):
        result = determinants(lo,hi,None,n,derivative=True,ratio_slope=True)
        assert rational(Fraction(99,100)) < result and result < rational(Fraction(101,100))
    print('34 inverse-period cells: the full Ward-ratio mass derivative lies between 0.99 and 1.01')
    assert 840*(39+2592) < 39**4


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
