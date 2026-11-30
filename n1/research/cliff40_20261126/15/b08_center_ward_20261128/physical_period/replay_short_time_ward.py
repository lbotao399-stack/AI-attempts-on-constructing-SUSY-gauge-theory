"""Reconstruct the original six thermal Ward rows from interval-valued shorter gaps."""
from fractions import Fraction
from math import comb

from replay_mass_curve import add, mul_const, ward


def coefficients(n, degree):
    """Power coefficients of the shifted Chebyshev truncation to y**n."""
    if not 0 <= degree <= n:
        raise ValueError("require 0 <= degree <= n")
    previous = []
    current = [1]
    result = [0] * (degree + 1)
    for k in range(degree + 1):
        weight = comb(2*n, n-k) * (1 if k == 0 else 2)
        for i, value in enumerate(current):
            result[i] += weight * value
        if k == degree:
            break
        if k == 0:
            following = [-1, 2]
        else:
            following = [0] * (k+2)
            for i, value in enumerate(current):
                following[i] -= 2*value
                following[i+1] += 4*value
            for i, value in enumerate(previous):
                following[i] -= value
        previous, current = current, following
    return [Fraction(value, 4**n) for value in result]


def remainder(n, H, degree):
    """Upper bound for |y**n - polynomial(y)|/(1+y**H) on y >= 0."""
    if not 0 <= degree <= n < H:
        raise ValueError("require 0 <= degree <= n < H")
    return sum((Fraction(2*comb(2*n, n-k)*(H+k)**(H+k)*(H-k)**(H-k),
                         4**n * H**(2*H))
                for k in range(degree+1, n+1)), Fraction(0))


def enclose_products(inputs, n, H, tilt, envelope):
    """Return six enclosures and (numerator, determinant) in squared vacuum units.

    Input rows are (c1,c2,tau1,tau2,s1,s2) as rational endpoint pairs, at
    equally spaced disjoint gaps. n and H count steps of that same stride.
    tilt is the per-stride positive exponential. envelope bounds each
    projected full, electric and magnetic moment at the first gap and its
    two neighbors plus tilt**H times the corresponding last moment.
    """
    tilt = Fraction(tilt)
    envelope = Fraction(envelope)
    rows = list(inputs)
    if not rows or tilt <= 0 or envelope < 0:
        raise ValueError("need short rows, a positive tilt and a nonnegative envelope")
    degree = len(rows)-1
    error = remainder(n, H, degree) * envelope / tilt**n
    values = [(Fraction(0), Fraction(0)) for _ in range(6)]
    for k, (weight, row) in enumerate(zip(coefficients(n, degree), rows, strict=True)):
        if len(row) != 6:
            raise ValueError("a Ward record must contain six intervals")
        weight *= tilt**(k-n)
        for i, endpoints in enumerate(row):
            lo, hi = map(Fraction, endpoints)
            if lo > hi:
                raise ValueError("reversed interval")
            values[i] = add(values[i], mul_const((lo, hi), weight))
    # c1,c2 are sums/differences of 2 positive curves. The tau rows use
    # 3 centered differences per spin divided by 2. The s rows use 4.
    values = [(lo-count*error, hi+count*error)
              for (lo, hi), count in zip(values, (2,2,3,3,4,4), strict=True)]
    return values, ward(values)


def enclose_direct_products(inputs, n, H, tilt, envelope):
    """Reconstruct the normalized numerator and determinant as two scalar curves."""
    tilt, envelope = Fraction(tilt), Fraction(envelope)
    inputs = list(inputs)
    if not inputs or tilt <= 0 or envelope < 0:
        raise ValueError("need measured products, a positive tilt and a nonnegative envelope")
    degree = len(inputs)-1
    error = remainder(n, H, degree) * envelope**2 / tilt**(2*n)
    result = [(Fraction(0), Fraction(0)) for _ in range(2)]
    for k, (a, pair) in enumerate(zip(coefficients(n, degree), inputs, strict=True)):
        if len(pair) != 2:
            raise ValueError("supply the numerator and determinant bounds")
        for i, interval in enumerate(pair):
            lo, hi = map(Fraction, interval)
            if lo > hi:
                raise ValueError("reversed product interval")
            result[i] = add(result[i], mul_const((lo,hi), a*tilt**(2*(k-n))))
    return [(lo-count*error, hi+count*error)
            for (lo,hi), count in zip(result, (24,12), strict=True)]


def check():
    for n in range(1, 10):
        for degree in range(n+1):
            a = coefficients(n, degree)
            err = remainder(n, n+3, degree)
            for y in map(Fraction, ("0", "1/3", "1", "9/8", "2", "13")):
                value = sum(c*y**i for i, c in enumerate(a))
                assert abs(y**n-value) <= err*(1+y**(n+3))
            assert sum(abs(c) for c in a) <= 6**degree
    period = 300
    x = Fraction(31,32)
    tilt = Fraction(33,32)

    def spin_curves(t, spin, swap):
        sign = -spin if swap else spin
        e, b = (1,4) if sign == 1 else (4,1)
        electric = e*x**t + b*x**(period-t)
        magnetic = b*x**t + e*x**(period-t)
        return electric+magnetic, electric, magnetic

    def original(t, swap):
        full, slopes = [], []
        for spin in (1,-1):
            full.append(spin_curves(t, spin, swap)[0])
            prev = spin_curves(t-1, spin, swap)
            after = spin_curves(t+1, spin, swap)
            h, e, b = [(right-left)/2 for left,right in zip(prev, after, strict=True)]
            slopes.append((h, e-b))
        (hp,dp),(hm,dm) = slopes
        return (full[0]-full[1], sum(full), (hp+dp+hm+dm)/2,
                (hp+dp-hm-dm)/2, -dp-dm, -dp+dm)

    for stride, degree in ((1,65),(3,27)):
        first = 100 - stride*((100-5)//stride)
        n = (100-first)//stride
        H = (period//2-first-1)//stride
        for swap in (False, True):
            cap = max(a + tilt**(stride*H)*b
                      for spin in (1,-1) for j in (-1,0,1)
                      for a,b in zip(spin_curves(first+j,spin,swap),
                                     spin_curves(first+j+stride*H,spin,swap),strict=True))
            inputs = [[(v,v) for v in original(first+k*stride, swap)] for k in range(degree+1)]
            enclosed, products = enclose_products(inputs, n, H, tilt**stride, cap)
            direct = original(100,swap)
            reference = ward([(v,v) for v in direct])
            direct_enclosures = enclose_direct_products([ward(row) for row in inputs],
                                                        n, H, tilt**stride, cap)
            assert all(lo <= v <= hi for (lo,hi),(v,_) in zip(direct_enclosures,reference,strict=True))
            assert direct_enclosures[0][1] < 0 if swap else direct_enclosures[0][0] > 0
            assert direct_enclosures[1][0] > 0
            assert all(lo <= v <= hi for (lo,hi),v in zip(enclosed,direct,strict=True))
            assert all(lo <= v <= hi for (lo,hi),(v,_) in zip(products,reference,strict=True))
            numerator, determinant = products
            assert numerator[1] < 0 if swap else numerator[0] > 0
            assert determinant[0] > 0
    print("Weighted polynomial checks and four signed thermal two-history reconstructions passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable interval certificate assertions")
    check()
