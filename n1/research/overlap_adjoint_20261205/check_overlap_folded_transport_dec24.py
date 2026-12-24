"""Finite checks for the thermal transport proof, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
No large-lattice estimate follows from a finite test.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from sympy import I, Matrix, Rational, cancel, diag, diff, expand, eye, symbols, zeros

checks = Counter()


def require(label, condition):
    if not condition:
        raise AssertionError((label, checks[label]))
    checks[label] += 1


def powers():
    # Exponents in length R. For D*w/w the maximum of the affine
    # pieces is convex on each side of a=1/2. The r break at 1/2 is
    # included as well. Use closed endpoints for the three intervals.
    half, gap = Q(1, 2), Q(1, 50)
    points = [Q(0), gap, half, 1-gap, Q(1)]

    def w(a):
        return max(Q(0), half-a)

    def d(r, a):
        return max(1-r, 2*r-a)

    for a, r in product(points, repeat=2):
        cost = d(r, a)+w(r)-w(a)
        grad = (1+r)/2+w(r)-w(a)
        require("iteration", max(cost, grad) <= 3*half)
        require("time primitive", 2*r+w(r) <= 2)
        if gap <= r <= 1-gap:
            require("middle", cost <= 3*half-2*gap)
        if r >= gap:
            require("smooth end", d(r, 1)+w(r) <= 3*half-2*gap)
        for u in points:
            pair = d(r, a)+d(u, r)+w(u)-w(a)
            if max(r, u) <= gap:
                require("short twice", pair <= 5*half)
            if min(r, u) >= 1-gap:
                require("long twice", pair <= 5*half+gap)
            if r <= gap and u <= 1-gap:
                require("second smooth bound",
                        d(r, 1)+d(u, r)+w(u) <= 3-2*gap)
    require("early contraction", 2+2*gap+Q(13, 16) == Q(1141, 400) < Q(29, 10))
    require("contraction error", Q(11, 4) < Q(29, 10))
    require("three steps", Q(29, 10)+3*half < 9*half-Q(1, 25))
    # Three types of interval. In any alternating triple there
    # is a short differentiation immediately left of a long one.
    for p, q, s in product("SML", repeat=3):
        require("triple cases", "M" in (p, q, s) or p == q or q == s
                or (p, q) == ("S", "L") or (q, s) == ("S", "L"))

    eps = Q(1, 10**8)
    alpha = Q(2, 3)+eps
    n = 12000
    excess = n*(3*alpha/2-1)
    require("depth growth", excess == Q(9, 50000))
    for nlong in range(n+1):
        if nlong >= 12:
            cost = excess+nlong*(alpha-1)
        else:
            longest = n//(nlong+1)
            require("string length", longest >= 1000)
            cost = excess+alpha*(8-Q(longest//3, 25))
        require("last generation", cost < -Q(7, 2))
    for exponent in (excess+alpha*Q(73, 50)-1, excess+alpha*Q(74, 25)-2,
                     excess+alpha-1, alpha-1, excess-1,
                     excess-2+3*alpha/2):
        require("rejection cost", exponent < -Q(1, 50))
    require("stationary support speed", excess-half < 0)
    require("endpoint", -1-3*alpha == -3-3*eps)
    require("spectral comparison", -Q(76, 25) < -3-3*eps)
    require("child volume", -4-2*eps+4*(1+eps/4) == -eps)
    require("descent", (1-(1+eps/4))/2 == -eps/8)
    require("mean norm", (-eps/8)/2 < -eps/32 < 0)


def intervals():
    for cap in range(7):
        time = [(1, 0, 1)]+[(2**i, 4**(i-1), 4**i) for i in range(1, cap+1)]
        for start in range(cap+1):
            d = 2**start
            telescoped = Counter()
            for r, left, right in time:
                k = max(d, r)
                telescoped[k, left] += 1
                telescoped[k, right] -= 1
                for h in [2**i for i in range(cap+1)]:
                    shorter = set(2**i for i in range(cap+1) if 2**i <= k)
                    longer = set(2**i for i in range(cap+1) if 2**i > k)
                    require("each force exactly once", (h in shorter)+(h in longer) == 1)
                    if h > k:
                        require("long failed patch", Q(k**4, h**3*k) <= Q(h, k))
                    else:
                        require("short failed patch", Q(h**4, h**3*k) <= 1)
            expected = Counter({(d, 0): 1, (2**cap, 4**cap): -1})
            for i in range(start, cap):
                expected[2**i, 4**i] -= 1
                expected[2**(i+1), 4**i] += 1
            require("common mask telescope", dict((p, v) for p, v in telescoped.items() if v)
                    == dict(expected))


def haar():
    # Left multiplication by the three imaginary units on a unit quaternion.
    u, v, w, z = symbols("u v w z", real=True)
    x = Matrix([u, v, w, z])
    vectors = (Matrix([-v, u, -z, w]), Matrix([-w, z, u, -v]),
               Matrix([-z, -w, v, u]))

    def deriv(i, f):
        return sum(s*diff(f, t) for s, t in zip(vectors[i], x))

    def bracket(i, j, f):
        return expand(deriv(i, deriv(j, f))-deriv(j, deriv(i, f)))

    for vec in vectors:
        require("Haar tangent", expand(vec.dot(x)) == 0)
        require("axis divergence", vec.jacobian(x).trace() == 0)
    a, p = symbols("beta p", positive=True)
    for k in range(1, 5):
        energy = (1-u)+k*v*w
        primitive = v**k*w+2*z*u**2
        mask = (1+z)**k
        collar = w**2-v**3
        tilt = v**2+u*z
        for i in range(3):
            require("noncommuting axes",
                    expand(bracket(i, (i+1) % 3, primitive)
                           +2*deriv((i+2) % 3, primitive)) == 0)
        velocity = [mask*deriv(i, primitive) for i in range(3)]
        density = -a*energy+collar+p*tilt
        direct = tilt+sum(deriv(i, vel)+vel*deriv(i, density)
                          for i, vel in enumerate(velocity))/a
        direction = sum(vel*deriv(i, energy) for i, vel in enumerate(velocity))
        change = sum(mask*(deriv(i, deriv(i, primitive))
                           +deriv(i, collar+p*tilt)*deriv(i, primitive))
                     +deriv(i, mask)*deriv(i, primitive) for i in range(3))
        require("mask divergence and signs", cancel(direct-tilt+direction-change/a) == 0)
        require("mask derivative matters",
                expand(sum(deriv(i, mask)*deriv(i, primitive) for i in range(3))) != 0)


def spectral():
    # An exact 12-slot overlap-circle example, with one singular quartet.
    # This checks the matrix algebra, not gauge-measure probabilities.
    c = diag(*([Matrix([[0, 1], [-1, 0]])]*6))
    gamma4 = zeros(4)
    gamma4[:2, 2:] = eye(2)
    gamma4[2:, :2] = eye(2)
    gamma = diag(*([gamma4]*3))
    for r in range(1, 5):
        z = (1+I*r)/(1+r*r)
        d = diag(0, 0, 0, 0, z, z, z.conjugate(), z.conjugate(), 1, 1, 1, 1)
        sign = gamma*(2*d-eye(12))
        require("Hermitian polarity", sign.H == sign and (sign**2-eye(12)).applyfunc(cancel).is_zero_matrix)
        require("Majorana transpose", d.T*c == c*d)
        require("half overlap", (eye(12)+gamma*sign)/2 == d)
        for l in range(2, 9):
            m = Rational(1, l)
            dm = m*eye(12)+(1-m)*d
            t2 = m*m/(1-m*m)
            positive = t2*(d.H*d+t2*eye(12)).inv()
            g = m*dm.inv()
            require("positive reading", (g.H*g-positive).applyfunc(cancel).is_zero_matrix)
            require("all kernel slots", positive[:4, :4] == eye(4))
            skew = dm.inv()*c.inv()
            require("skew contact", skew.T == -skew)
            pf = (c*dm)[0, 1]
            for i in range(2, 12, 2):
                pf *= (c*dm)[i, i+1]
            require("undivided orientation", cancel(pf**2-(c*dm).det()) == 0 and cancel(pf) > 0)
            q = skew[0, 1]*skew[2, 3]-skew[0, 2]*skew[1, 3]+skew[0, 3]*skew[1, 2]
            require("four poles", cancel(m*m*q-1) == 0)
            require("saturation", cancel(pf*q-(m*m+(1-m*m)*z*z.conjugate())) == 0)


if __name__ == "__main__":
    powers()
    intervals()
    haar()
    spectral()
    print(dict(checks))
    print("PASS", sum(checks.values()), "finite checks")
