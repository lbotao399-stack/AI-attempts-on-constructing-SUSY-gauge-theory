"""Independent small controls for the rational-window sign argument.

g is a rescaled log ratio, so the energy is -g'. We test exact
quadratic readings and use Decimal exponentials for positive ratios.
These examples supply no estimate on the physical family.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product


def require(test, label):
    if not test:
        raise ArithmeticError(f"window regression in {label}")


def decimal(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def slopes():
    passes = failures = 0
    with localcontext() as ctx:
        ctx.prec = 70
        pi = Decimal("3.141592653589793238462643383279502884197169399375105820974944592")
        for i, left, n, m, d in product(range(3), (Q(1, 9), Q(4, 3), Q(2)),
                                         (2, 5, 39, 211), range(-2, 3), range(-3, 4)):
            vol = 81**i
            kappa = 3/(4*pi**2*vol)
            # The chord lies strictly inside a rational interval
            # approaching 'left' from below, including the right edge.
            w = left/(n+1)
            a, b = left-w, left-w/4
            u, v = a + w/3, a + w/3 + w/n**3
            require(0 < a < u < v < b < left <= 2, "window")
            g = lambda x: (m*x+d*x*x)/vol
            energy = lambda x: -(m+2*d*x)/vol
            slope = (g(v)-g(u))/(v-u)
            require(slope == -energy((u+v)/2), "negative energy")
            ratios = [(decimal(g(x))/kappa).exp() for x in (u, v)]
            value = kappa*(ratios[1].ln()-ratios[0].ln())/decimal(v-u)
            require(abs(value-decimal(slope)) < Decimal("1e-48"), "bare units")
            eps = Q(1, 4*vol)
            if slope <= eps:
                passes += 1
            else:
                failures += 1
                require(g(v)-g(u) > eps*(v-u), "ascending obstruction")
            # At a point of strict slope slack one can choose a
            # rational step without any preset lower bound.
            if -energy(u) <= eps/2:
                step = min((b-u)/2, eps*vol/(4*(1+abs(d))))
                require(g(u+step)-g(u) <= eps*step, "right slope")
    require(passes and failures, "two-sided coverage")
    return passes, failures


def panels():
    cases = 0
    for scale, gain, eps, share, slack in product(
            (Q(1, 10**8), Q(1), Q(10**6)), (Q(1, 3), Q(1), Q(12)),
            (Q(1, 16), Q(1)), (Q(0), Q(1, 4), Q(1)), (Q(1), Q(3))):
        floor = scale*gain/4
        a = floor*slack
        tau = share*eps*floor/2
        sigma = (1-share)*eps*floor/84772
        q = -84772*sigma
        e = (q-2*tau)/a
        require(abs(a*e-q) == 2*tau and -q == 84772*sigma, "extremal errors")
        require(-e <= eps and (-e == eps) == (a == floor), "relative charge")
        if a == floor:
            require(-(q-2*tau-eps*floor/100)/a > eps, "unpaid remainder")
        cases += 1
    return cases


def buffer():
    checks = 0
    for cost, frac, pos in product((Q(1, 7), Q(3), Q(32)), range(1, 11), range(31)):
        hi, radius = 4*cost, 32*cost
        delta = cost*frac/10
        x = cost + cost*pos/10
        y = x-delta
        require(0 <= x-cost <= y <= x <= hi == radius/8, "translated disk")
        require(cost <= 2*cost <= hi-cost, "retained cut")
        require(x+delta <= radius*Q(7, 8), "common neighborhood")
        # The smaller upper disk suffices. Its anchor may differ.
        for p in (0, 1, 7):
            V = 81**p
            w, new, loss = -2*V, 3*V, 5
            require(new-w <= loss*V and new-(loss+1)*V == w-V, "repricing")
            checks += 1
    return checks


if __name__ == "__main__":
    good, bad = slopes()
    print(f"PASS {good} accepted and {bad} rejected rational chords, "
          f"{panels()} relative panels, {buffer()} translated lower bounds")
