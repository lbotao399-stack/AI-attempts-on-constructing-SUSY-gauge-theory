"""Two-spin source-clock certificate on the stated finite-energy measure."""
from fractions import Fraction as F


def verify():
    atoms = ((F(1,2), F(1), F(1)), (F(3,2), F(1,2), F(1,4)))
    u = v = a = b = 0
    for q, e, weight in atoms:
        f = (1/q-q)/2
        u += weight*f
        v += weight*f*q**12
        a += 2*weight*e*f*q**12
        b += 2*weight*e*f
    assert (u,v,a,b) == (F(31,48), F(-885723,65536), F(-885711,65536), F(67,48))
    x, y = F(-885687,65536), F(-139,48)
    for q,e,_ in atoms:
        assert -a+x*e+q**12*(b+y*e) == 0
    assert (-a*u+b*v) == -(b*x+a*y)/2 == F(-166075,16384)
    print('two-spin four-column Ward numerator / Z^2', -a*u+b*v)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
