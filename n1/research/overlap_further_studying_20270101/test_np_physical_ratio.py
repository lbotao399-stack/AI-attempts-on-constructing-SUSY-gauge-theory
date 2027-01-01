"""Check graded and secondary source normalizations over exact rationals."""
from fractions import Fraction as Q
from itertools import product


def run():
    count = 0
    for p, u, k, xi, d in product(map(Q, [-5, 2, 7]), repeat=5):
        ell = -k*p/(4*u)
        delta = ell*u-k*p
        a = -xi*d/delta
        for n in (2, 3, 7, 17):
            s, x, c, z, y, g, m = (Q((-1)**(i*n)*(i+n), 1+i*n)
                                     for i in range(1, 8))
            pm = p*x*x/z
            um = u*s*c/z
            km = k*s*s/(x*(m*g)**2)
            lm = ell*s*x/(c*(m*g)**2)
            am = a*g*y/x
            dm = d*y/(z*g*m*m)
            assert km*pm == -4*lm*um != 0
            assert am*5*lm*um == -xi*s*s*dm
            # Choose the two higher units from the measured descendants.
            xx = -km
            cc = 4*km*lm/3
            assert km/xx == -1
            assert lm*xx/cc == Q(-3, 4)
            pp = xx**2*pm
            uu = cc*um
            assert pp == -3*uu != 0
            # Under these changes U and YX track C and X^2 respectively.
            # q carries the extra phase g, both sources track the same xi.
            U = s*s*c*cc/g
            W = s*s*(x*xx)**2/g
            assert s*U*u/(p*W) == Q(-1, 3)
            count += 1
    print("Physical ratio and secondary sources: %d exact changes passed" % count)


if __name__ == "__main__":
    run()
