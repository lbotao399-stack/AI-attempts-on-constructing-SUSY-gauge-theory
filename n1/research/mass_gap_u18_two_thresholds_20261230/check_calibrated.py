"""Independent checks of the scale choices, strip extension and cell floor."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import ceil


def require(test, label):
    if not test:
        raise ArithmeticError(f"calibration regression in {label}")


def scales():
    # Interior, endpoints and nonconstant, nonmonotone remainders.
    # Allow the last decimal places to round either way at the endpoints.
    count = 0
    with localcontext() as ctx:
        ctx.prec = 72
        tol = D("1E-62")
        pi = D("3.1415926535897932384626433832795028841971693993751058209749445923078164")
        alpha, step = 3/pi**2, D(3).ln()
        lower = alpha*step/2
        for j, b, amplitude in product([0, 1, 8], [D(0), 1/pi**2, D(2)], [D(0), lower]):
            cost = (alpha+b)*step+amplitude
            radius = 16*cost
            require(0 < lower <= cost and 2*cost == radius/8, "disk width")

            def base(n):
                exact = D(32 * 3**(j+n))
                t = D(32).ln() + (j+n)*step
                require(abs(exact.ln()-t) < tol, "time at the physical spacing")
                return alpha*t + b*(1+t).ln() + (n % 2)*amplitude

            for n in [0, 1, 2, 5, 31, 64, 100]:
                left, right = base(n), base(n+1)
                shift = right-left
                require(left > 0 and lower-tol <= shift <= cost+tol, "step")
                for x in [cost, cost*D("1.5"), 2*cost]:
                    y = x-shift
                    require(y >= -tol and y <= x-lower+tol, "shifted strip")
                    require(abs(right+y-(left+x)) < tol, "one bare coupling")
                    for i in [0, 1, 8]:
                        size = 3**(i+1)*32*3**(j+n)
                        require(size == 3**i*32*3**(j+n+1) and size % 32 == 0,
                                "translated lattice")
                        energy_large = Q(101, 37*3**(4*(i+1)))
                        energy_small = Q(101, 37*3**(4*i))
                        require(81*energy_large == energy_small, "four-volume orientation")
                        count += 1
    return count


def bands():
    # Work with log prices, avoiding any exponentiation or fitted constants.
    count = 0
    for cost, step, pad, deficit, eta in product(
            [Q(3), Q(11, 2)], [Q(1, 2), Q(2)], [Q(1), Q(4)], [Q(0), Q(2)], [Q(1, 7), Q(2)]):
        depth = ceil(cost/step)
        for i, x in product(range(depth+2), [cost, cost+step/3, 2*cost]):
            h, e, y = deficit, Q(-13, 17), x
            log_overhead = Q()
            moves = 0
            while moves < i and y > cost:
                moves += 1
                y -= step
                h = pad+81*h
                e *= 81
                log_overhead += eta*pad/81**moves
                require(eta*h/81**moves == log_overhead+eta*deficit, "band price")
            require(0 <= y and moves <= depth and (moves == i or y <= cost), "termination")
            require(e/81**moves == Q(-13, 17), "band energy")
            count += 1
    return count


def calibration():
    count = 0
    for n0, level, m, h, nu in product(
            [Q(1, 3), Q(1), Q(13)], [0, 1, 5, 12], [Q(-5), Q(0), Q(3)],
            [Q(0), Q(1, 7), Q(4)], [Q(1, 5), Q(7)]):
        vol = (n0/(2*3**level))**4
        k = Q(4)
        shift = max(0, m)
        for i in [0, 3, 13]:
            log_d = -(3**(4*i))*h
            fine = m-log_d/(n0*3**i)**4
            require(fine == m+h/n0**4, "one deficit per box")
            old_weight = (fine+m+1)*vol
            log_weight = (shift+h/n0**4+shift+1)*vol
            log_bound = (shift+k/n0**4+shift+1)*vol
            require(old_weight <= log_weight and 0 <= log_weight <= log_bound,
                    "nonnegative enlarged weight")
            log_lead, log_cost = Q(-3), Q(2)
            log_floor = log_lead-nu*(log_cost+log_bound)
            require(log_floor <= log_lead-nu*(log_cost+log_weight), "uniform cell floor")
            count += 1
    return count


def mesh():
    count = 0
    for size, x in product([0, 1, 3, 7, 100, 10000], [Q(1, 100003), Q(2, 11), Q(2, 3), Q(1)]):
        # y is in the right-endpoint grid. It is positive even in the first cell.
        k = ceil(x*(size+1))-1
        y = Q(k+1, size+1)
        require(0 <= k <= size and 0 < y <= 1 and 0 <= y-x < Q(1, size+1),
                "positive moving node")
        require(x != 1 or y == 1, "right boundary")
        count += 1
    return count


print(f"PASS {scales()} bare box translations, {bands()} strip transports, "
      f"{calibration()} log-scale calibration bounds and {mesh()} moving grid cases")
