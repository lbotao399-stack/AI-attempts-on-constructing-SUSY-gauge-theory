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


def check_reflected_losses(period):
    # Data are forward amplitudes in the electric and magnetic directions.
    atoms = [(F(7,8),{1:(2, F(-1,7)), -1:(F(1,5), 3)}),
             (F(5,6),{1:(1, F(1,3)), -1:(F(-1,4), 2)})]
    j = period//3-1

    def gram(spin,k,i,l):
        return sum(q**k * source[spin][i]*source[spin][l]
                   + q**(period-k) * source[-spin][i]*source[-spin][l]
                   for q,source in atoms)

    def loss_parts(spin,i,l):
        forward = sum((1-q**2)*q**j*source[spin][i]*source[spin][l]
                      for q,source in atoms)
        reverse = sum((q**-2-1)*q**(period-j)*source[-spin][i]*source[-spin][l]
                      for q,source in atoms)
        assert forward-reverse==gram(spin,j,i,l)-gram(spin,j+2,i,l)
        return forward,reverse

    full,contrast = {},{}
    for spin in (-1,1):
        for i in (0,1):
            assert gram(spin,period-j,i,i)==gram(-spin,j,i,i)
        dominant,minor = (0,1) if spin==1 else (1,0)
        d,rd = loss_parts(spin,dominant,dominant)
        u,ru = loss_parts(spin,minor,minor)
        mixed,rmixed = loss_parts(spin,dominant,minor)
        assert 0<=u<d and mixed**2<=u*d and rmixed**2<=ru*rd
        full[spin] = d+u+2*mixed-rd-ru-2*rmixed
        contrast[spin] = d-u-rd+ru
        assert min(full[spin],contrast[spin])>0
    def centered(spin, i, l):
        return (gram(spin,j+2,i,l)-gram(spin,j,i,l))/2
    slopes = {s:sum(centered(s,i,l) for i in (0,1) for l in (0,1)) for s in (-1,1)}
    diag = {s:centered(s,0,0)-centered(s,1,1) for s in (-1,1)}
    numerator = slopes[1]*diag[-1]-slopes[-1]*diag[1]
    assert -4*numerator==full[1]*contrast[-1]+full[-1]*contrast[1]>0


def verify():
    for period in (357,360):
        check_reflected_losses(period)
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
