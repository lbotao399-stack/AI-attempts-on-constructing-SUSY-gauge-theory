"""Certify the earlier-drop Gram estimate and its finite paired counterexample."""
from fractions import Fraction as F

from flint import arb, ctx


def ball(number):
    return arb(number.numerator)/number.denominator


def verify_gram(plus, alpha, penalty, drop_price, margin):
    # Each dyadic cell [i/m,(i+1)/m] is enclosed by its midpoint-radius ball.
    pending = [(0, 1)]
    leaves = 0
    while pending:
        i, m = pending.pop()
        x = arb(2*i+1, 1)/(2*m)
        value = x**4
        if i:
            slope = 2048*(-x.log()/2048).sinh()*value
        else:
            # h sinh(u/h) <= sinh(u) <= exp(u) for u >= 0, so K <= X^3.
            slope = arb(1, 1)/(2*m**3)
        drop = x*(1-x)
        dominant = ((slope if plus else 0) - ball(alpha)*value - ball(penalty/96)
                    - ball(drop_price)*(drop-ball(F(2,9))) - ball(margin))
        cross = slope/2 - ball(alpha)*value
        minority = (0 if plus else slope) - ball(alpha)*value + ball(penalty)
        if minority > 0 and dominant*minority - cross*cross > 0:
            leaves += 1
        else:
            assert m < 2**20
            pending.extend(((2*i, 2*m), (2*i+1, 2*m)))
    return leaves


def reflected_bounds():
    h, t = 2048, 2**28
    reflected = 8*h/(F(8,3)*(t+4*h-1))
    full_increment = F(33,4)*4*h/(F(8,3)*(t+4*h))
    diagonal_increment = 16*h/(F(8,3)*(t+4*h))
    assert F(1,12000) - reflected - F(13,100)*full_increment > F(1,25000)
    assert F(1,37000) - reflected > F(1,250000)
    assert F(1,96)+diagonal_increment < F(103,1000)**2
    assert F(1,9)-F(103,1000) > F(1,125)
    assert F(2,9)+diagonal_increment < F(12,25)**2
    assert (F(12,25)+F(103,1000))**2 < F(7,20)
    upper = F(7,20)*(F(3,32)*(1+F(103,1000))**2+2*reflected)
    assert upper < F(1,24)
    assert (F(1,25000)+F(1,250000))/125**2 == F(11,3906250000)
    assert F(12,41472) == F(1,3456)


def counterexample():
    h, t = 2048, 2**28
    n, origin = 3*t, t-4*h
    x = (arb(12)/5).log()/h
    y = (arb(50)/17).log()/h
    # Forward spin, energy, early weight, electric and magnetic amplitudes.
    atoms = [(1, x, arb(11)/12, 1, 0), (1, x/1000, arb(1)/12, 1, arb(3)/8),
             (-1, y, 1, -arb(1)/9, 1)]
    def reading(spin, clock, mark):
        return sum(w*(-energy*((clock if spin == s else n-clock)-origin)).exp()*mark(e,b)
                   for s, energy, w, e, b in atoms)

    enclosures = {
        1: ((2228,2229), (117,118), (1315,1316)),
        -1: ((2243,2245), (123,124), (-1349,-1348)),
    }
    for spin in (1,-1):
        electric = lambda e,b: e*e
        magnetic = lambda e,b: b*b
        dom, other = (electric,magnetic) if spin == 1 else (magnetic,electric)
        early = reading(spin,origin,dom)
        drop = (reading(spin,origin+h,dom)-reading(spin,origin+2*h,dom))/early
        purity = reading(spin,origin,other)/early
        pair = lambda j: reading(spin,j,lambda e,b: e*(e+b))
        full = reading(spin,t,lambda e,b: (e+b)**2)
        slope = h*(pair(t-1)-pair(t+1))/(2*full)
        assert ball(F(999,1000)) < early and early < ball(F(1001,1000))
        for val, (lo,hi) in zip((drop,purity,slope), enclosures[spin], strict=True):
            assert lo < 10000*val and 10000*val < hi
    assert F(2228,10000) > F(2,9) and F(124,10000) < F(1,80)
    assert 1316-1348 == -32


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    ctx.prec = 160
    plus = verify_gram(True, F(13,100), F(51,100), F(81,100), F(1,12000))
    minus = verify_gram(False, -F(13,100), F(2,25), F(1,60), F(1,37000))
    reflected_bounds()
    counterexample()
    print('Certified spin Gram cells', plus, minus)
    print('Early purity 1/96 gives the strict negative quotient. The paired 1/80 example fails.')
