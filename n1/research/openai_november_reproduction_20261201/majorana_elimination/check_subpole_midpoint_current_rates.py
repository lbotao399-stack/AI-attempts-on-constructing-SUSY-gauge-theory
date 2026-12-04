"""Check the original two-spin products on finite positive thermal measures."""
from fractions import Fraction as F


def readings(qd, qm, ratio, period):
    j = period // 3 - 1
    reverse_d = qd**(period-2*j)
    reverse_m = qm**(period-2*j)
    denom = 1-reverse_d*reverse_m
    forward_d = (1-ratio*reverse_m)/denom
    forward_m = (ratio-reverse_d)/denom
    assert forward_d > 0 and forward_m > 0

    def diagonal(h):
        return (forward_d*qd**h + forward_m*reverse_m/qm**h,
                forward_m*qm**h + forward_d*reverse_d/qd**h)

    assert diagonal(0) == (1, ratio)
    # Each unmixed clover at the opposite cut occurs in the opposite spin.
    for h in range(3):
        assert diagonal(period-2*j-h) == diagonal(h)[::-1]
    return [diagonal(h) for h in range(3)]


def ward_products(rows):
    (d0, u0), (d1, u1), (d2, u2) = rows
    dd, du = (d2-d0)/2, (u2-u0)/2
    full = d1+u1
    # c2=p+ + p-, c1=p+ - p-. Mixed plane overlaps vanish for the atoms.
    c1, c2 = 0, 2*full
    tau1, tau2 = dd+du, dd-du
    s1, s2 = 2*(dd+du)-2*tau1, -2*tau2
    numerator = tau1*s2-tau2*s1
    denominator = c1*tau2-c2*tau1
    assert numerator == 2*(du**2-dd**2)
    assert denominator == -2*full*(du+dd)
    return numerator, denominator


def verify():
    for period in (357,360):
        slow, fast = F(19,20), F(9,10)
        first = readings(slow,fast,F(3,4),period)
        second = readings(fast,slow,F(3,4),period)
        assert first[0] == second[0]
        p1, delta1 = ward_products(first)
        p2, delta2 = ward_products(second)
        assert p1 > 0 > p2 and min(delta1,delta2) > 0
        # Both centered slopes of the full norm are negative. Each intermediate
        # positive measure therefore has a positive denominator as well.
        assert all(sum(rows[2]) < sum(rows[0]) for rows in (first,second))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
    print('PASS: matched early readings, thermal adjunction and both numerator signs at odd and even period.')
