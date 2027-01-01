"""Source differentiation and a singular primitive with an arbitrary kernel term."""
from fractions import Fraction as F
from math import factorial


def series_check():
    for c in (F(17), F(-7, 13), F(10**21)):
        a, b, d, h = F(-2), F(7), F(19), F(-11)
        for n in range(17):
            # d_f B in direction h, with B=exp(a t-c d t^2),
            # d_f a=b, d_f d=2h. Compare all external powers.
            def coeff(n):
                return sum(a**(n-2*i)*(-c*d)**i/(factorial(n-2*i)*factorial(i))
                           for i in range(n//2+1))
            deriv = 0
            for j in range((n+1)//2+1):
                i = n+1-2*j
                deriv += ((i*b/a+2*j*h/d)*a**i*(-c*d)**j/
                          (factorial(i)*factorial(j)))
            assert deriv == b*coeff(n)-2*c*h*coeff(n-1)


def spin_check():
    def eps(i, j):
        return j-i
    for gamma in range(2):
        for k in range(2):
            def coeff(i, j):
                return F(2, 3)*(eps(j, i)*(k == gamma)+eps(gamma, i)*(k == j))
            assert (coeff(0, 1)-coeff(1, 0))/2 == eps(1, 0)*(k == gamma)
            assert F(3, 2)*coeff(1-gamma, 1-gamma) == (
                eps(gamma, 1-gamma)*(k == 1-gamma))


def primitive_check():
    # q(a,b,c)=(a,b). Third direction is a kernel lost by taking q.
    # P=(r^-1+3r,2r^2). B=(-r^-2+3,4r,r^-3).
    # b=(-r^-2,0,r^-3). K integrates B-b.
    for n in range(1, 14):
        r = F(1, 2**n)
        for j in (1, 3, 8):
            s = r/2**j
            p = (1/s+3*s, 2*s*s)
            local = (1/s, F(0))
            integrated = (1/r-1/s, F(0), F(1, 2)*(1/s**2-1/r**2))
            assert tuple(x+y for x, y in zip(local, integrated)) == (1/r, 0)
            t = tuple(x+y for x, y in zip(p, integrated))
            k = (3*(r-s), 2*(r*r-s*s))
            assert tuple(x+y for x, y in zip(t, k)) == (1/r+3*r, 2*r*r)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    series_check()
    spin_check()
    primitive_check()
    print("Source contact, spin projection and subtracted primitive checks passed")
