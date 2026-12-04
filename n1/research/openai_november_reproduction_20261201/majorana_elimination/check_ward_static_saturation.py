"""Highest scalar coefficient on one complete twelve-generator Majorana site."""

from math import comb, factorial

from check_november_qcd_saturation import gaussian_terms, multiply_factors, wedge


def check():
    # Three four-spin charge blocks C=diag(J,-J) on the saturated site.
    # Its oriented integral multiplies the top coefficient by (-1)^3.
    site_pairs = [(3 << (2*i), (-1)**i) for i in range(6)]
    # Two retained modes, intersite couplings in both directions, and a mark
    # with components on both sites. The retained vacuum can be singular.
    retained = 3 << 12
    physical_top = (1 << 14)-1
    marks = ({0: 1}, {3: 1}, {retained: 1}, {retained: 1, 3: 1})
    for value in (0, 5):
        common = [(retained, value), (1 | (1 << 12), 2), (2 | (1 << 13), -3)]
        common += [(1 | (1 << 3), 7), ((1 << 2) | (1 << 11), 4)]
        common_weight = multiply_factors(gaussian_terms(common))
        for mark in marks:
            readings = []
            for mass in range(7):
                insertion = multiply_factors(gaussian_terms((blade, mass*sign)
                                                for blade,sign in site_pairs))
                total = wedge(wedge(common_weight, insertion), mark)
                readings.append(-total.get(physical_top, 0))
            # A sixth forward difference extracts 6! times the top coefficient.
            difference = sum((-1)**(6-j)*comb(6,j)*z for j,z in enumerate(readings))
            assert difference == factorial(6)*(value*mark.get(0,0)+mark.get(retained,0))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
    print('Top scalar coefficient and retained source minors passed at both retained ranks.')
