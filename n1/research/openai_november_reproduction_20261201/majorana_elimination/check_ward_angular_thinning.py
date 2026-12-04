"""Exact finite-sweep gain for the all-period Ward coefficient 53/50."""
from fractions import Fraction as F
from math import factorial


def check():
    start,end = F(12,25),F(3,100)
    sweeps = 2048
    step = (start-end)/sweeps
    grid = 10**12
    total = 0
    for j in range(sweeps):
        t = start-j*step
        A = 6*(5+8*t)/(6+8*t)
        B = 96*t*(1+1/(6+8*t))
        a = 2*A/(4*A+B)
        collinear = 6*a/(6+8*t)
        helper = (1-2*a)/(6+8*t)
        cost = (6*((1-2*a-helper)**2+(5+8*t)*helper**2)
                +12*(a-collinear)**2+16*t*collinear**2+96*t*a**2)
        assert cost == A*B/(4*A+B)
        y = 8*step/(cost+8*(t-step))
        assert 0 < y < 1
        total += grid*4*(y-y*y/2)//1
    assert total == 3791128734246
    upper_log = F(2773,1000)
    assert sum(upper_log**j/factorial(j) for j in range(14)) > start/end
    assert F(total,grid)-upper_log-2*start*F(53,50) > F(528,10**6)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    print('2048 rational sweeps; logarithmic gain >',check(),'/ 10^12; u = 53/50')
