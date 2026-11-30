"""Exact Wilson and angular costs of a changed conditional density."""

from fractions import Fraction as F
from math import factorial, prod


def radial_cost(speeds, past, dimensions, tilt, ratio):
    axes = list(speeds) + [F(0)] * (4 - dimensions)
    near = sum(axes)/3
    far = 2*sum(axes)/(6+8*tilt)
    # One earlier and one later parallel helper per transverse axis.
    central = F(5, 6) + (5+8*tilt)/(6+8*tilt)
    target = central * sum((1-2*w)**2 for w in axes)
    side = 8*sum((a-b)**2 for i, a in enumerate(axes) for b in axes[:i])
    outer = 2*sum((a-near)**2 + (a-far)**2 for a in axes) + 8*tilt*far**2
    angular = 32*tilt*(sum(a*a for a in speeds[past:-1]) + ratio*speeds[-1]**2)
    return target + side + outer + angular


def certify(weights, tilt, threshold, table, expected):
    p = len(weights)
    r = F(weights[0], weights[1])
    costs = [radial_cost([F(x, 100) for x in row], j, p, tilt, r)
             for j, row in enumerate(table)]
    assert costs == expected
    degree = 2*sum(weights)
    coefficient = [F(1)] + [F(0)]*16
    for w in weights:
        coefficient = [sum(coefficient[j-k]*F(w**(2*k), factorial(k)**2)
                           for k in range(j+1)) for j in range(17)]
    returns = sum(F(factorial(2*j), 2*j*degree**(2*j))*coefficient[j] for j in range(1, 17))
    ratio = F(weights[0], degree)*prod(1+8*tilt/c for c in costs)
    z = (ratio-1)/(ratio+1)
    assert 0 < z < 1
    log_lower = 2*sum(z**(2*j+1)/(2*j+1) for j in range(36))
    assert log_lower+returns-2*tilt*threshold*F(sum(weights), p*weights[1]) > F(1, 1000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    certify([6, 5, 5, 5], F(1), F(77, 100), [(9, 9, 8), (21, 11, 10), (27, 27, 13)],
            [F(96346, 21875), F(7196, 1875), F(108611, 37500)])
    certify([13, 10, 10], F(2), F(319, 1000), [(4, 4), (15, 4)],
            [F(524173, 103125), F(1924597, 412500)])
    assert F(77, 100)-F(12, 25) == F(29, 100)
    assert F(77, 100)+F(12, 25) == F(5, 4)
    print("Five radial costs and both forest exponents passed, with margins above 1/1000.")
