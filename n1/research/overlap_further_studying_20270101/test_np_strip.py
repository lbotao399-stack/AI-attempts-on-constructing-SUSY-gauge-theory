"""Regression tests of the finite estimates in strip-pair and local-band-count."""
from cmath import exp, pi
from fractions import Fraction as F
from math import cos, log, sin, sqrt


def striped():
    checks = 0
    # Trigonometric polynomials test the two sums in (3) separately.
    weights = {j: 1/(1+abs(j))**3 for j in range(-19, 20)}
    for n in (9, 16, 47, 66, 131):
        vals = [complex(2 + cos(2*pi*x/n), sin(6*pi*x/n)) for x in range(n)]
        scale = sqrt(sum(abs(x)**2 for x in vals))
        vals = [x/scale for x in vals]
        C = n*sqrt(sum(abs(x-y)**2 for x,y in zip(vals, vals[1:]+vals[:1])))
        for m in (1, 3, 4, 8, 11, n):
            low = sum(C*a/(2*abs(j)*m) for j,a in weights.items()
                      if 0 < 2*abs(j)*m <= n)
            high = sum(a for j,a in weights.items() if 2*abs(j)*m > n)
            for phase in (1, -1):
                left = right = 0j
                for j,a in weights.items():
                    z = sum(abs(v)**2*exp(2j*pi*j*m*i/n) for i,v in enumerate(vals))
                    if j == 0:
                        assert abs(z-1) < 1e-12
                    elif 2*abs(j)*m <= n:
                        assert abs(z) <= C/(2*abs(j)*m)+1e-12
                        left += phase**j*a*z
                    else:
                        right += phase**j*a*z
                assert abs(left) <= low + 1e-12 and abs(right) <= high + 1e-12
                checks += 1
    return checks


def polarization():
    # Real 2 by 2 symmetric matrices on quaternionic lines.
    checks = 0
    for i in range(1, 7):
        for j in range(1, 9):
            a, b = F(3,4)+F(i,12), F(3,4)+F(i+1,16)
            x, y = F(3,4)+F(j,10), F(3,4)+F(j+2,9)
            for k in range(1, 9):
                c, s = F(1-k*k, 1+k*k), F(2*k, 1+k*k)
                # Apply a common 3-4-5 rotation after the relative one.
                def rotate(l, r, u, v):
                    return (u*u*l+v*v*r, v*v*l+u*u*r, u*v*(l-r))
                p, q, z = rotate(a,b,F(3,5),F(4,5))
                r, t, w = rotate(x,y,(3*c-4*s)/5,(4*c+3*s)/5)
                ans = (p+q)*(r+t)-(p*r+q*t+2*z*w)
                assert ans == a*(s*s*x+c*c*y)+b*(c*c*x+s*s*y)
                assert ans >= F(9,8)
                checks += 1
    return checks


def count():
    for n in (2, 4, 8, 16, 32, 64):
        # Positive shell at j/n with exactly j^4 modes at or below it.
        total = sum((j**4-(j-1)**4)*log(n/j) for j in range(1,n+1))
        integral = sum(j**4*log((j+1)/j) for j in range(1,n))
        assert abs(total-integral) < 1e-10*n**4
        assert integral <= n**4/4
    return 6


if __name__ == '__main__':
    print("Strip estimates: %d alias tests, %d paired rotations, %d count integrals"
          % (striped(), polarization(), count()))
