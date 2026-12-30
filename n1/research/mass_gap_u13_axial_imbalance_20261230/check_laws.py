"""Check the quantitative implications, including a sequence escaping every fixed probe window.

All tests are finite scalar examples. No random link law, fitted
coefficient or interacting hypothesis is inferred from the examples.
"""
from collections import Counter
from math import cos, exp, expm1, fsum, log, log1p, pi, sin, sqrt
from random import Random

stats = Counter()
rng = Random(4550)
t = log((1+sqrt(5))/2)


def bound(tag, x, y):
    if not x <= y+1e-10*max(1., abs(y)):
        raise AssertionError((tag, x, y))
    stats[tag] += 1


def same(tag, x, y):
    bound(tag, abs(x-y)/max(1., abs(y)), 0.)


def general(levels, weights):
    W = sum(weights)

    def avg(f):
        return fsum(w*f(j) for j, w in zip(levels, weights))/W

    def H(z):
        return avg(lambda j: exp(z*j/2))

    def cost(z):
        return expm1(z)+expm1(-z)

    V = avg(lambda j: j*j)
    p = avg(lambda j: int(j != 0))
    U = avg(lambda j: j*j*exp(abs(t*j)/4))
    c = avg(lambda j: cos(pi*(j % 8)/4))
    eta = 1-c
    bound("event", 4*p, V)
    bound("bias", eta, 2*p)
    bound("fourth tangent", V*V, avg(lambda j: j**4)*p)
    for s in (1/max(1, *map(abs, levels)), t, -t):
        Q = (H(s)**3*H(-2*s)+H(-s)**3*H(2*s))/2
        R = avg(lambda j: cost(s*j/2))
        bound("response", s*s*V, 4*R)
        bound("quartet", 1+s*s*V/8, Q)
        if abs(s) < t:
            bound("short step", 47*4*R, 48*s*s*V)
        else:
            bound("exponential", s*s*U, 32*(Q-1))
        if eta <= .5:
            bound("real phase losses", s*s*V, 32*(Q*c*c-1+2*eta))
    a = levels[weights.index(max(weights))]
    # Distinct levels, so this is precisely the atom mass.
    p0 = max(weights)/W
    n = int(2/p0)+1
    h = pi/(2*n)
    signal = [avg(lambda j: cos(k*h*(j-a)/2)) for k in range(n)]
    fourier = n+2*fsum((n-k)*signal[k] for k in range(1, n))
    direct = avg(lambda j: abs(sum(complex(cos(k*h*(j-a)/2),
                                          sin(k*h*(j-a)/2)) for k in range(n)))**2)
    same("kernel expansion", fourier/n**2, direct/n**2)
    bound("atom detection", p0-1/n, max(signal[1:]))
    bound("kernel atom", n*n*p0, fourier)
    # One-sided uncertainty, allowing fractional alarms.
    g = [rng.random() for _ in levels]
    miss = sum(w*max((1-cos(pi*(j % 8)/4))/2-f, 0)
               for w, j, f in zip(weights, levels, g))/W
    bound("classifier", eta/2, miss+sum(w*f for f, w in zip(g, weights))/W)


def bernoulli(L, N, mass):
    # The full two-sign polynomial is (1+x^2/L)^N (1+y^2/L)^N.
    # Normalized vacuum coefficients are nonnegative. The two counts
    # are independent binomials with success probability p.
    y = mass*mass/L
    p = y/(1+y)
    V = 32*N*p*(1-p)
    A = N*y

    def logH(s):
        return N*(log1p(y*exp(2*s))+log1p(y*exp(-2*s))-2*log1p(y))

    def phase(s):
        return N*log1p(-2*p*(1-p)*(1-cos(2*s)))

    # Direct compensation on each ray. The log terms of total
    # degree >=4 are bounded by (x^2/L)^2/(1-|x|^2/L) per copy.
    e = y*exp(4*t)
    bound("disk", e, .5)
    E = 8*N*e*e
    for s in (t, -t, 2*t, -2*t):
        bound("compensated real", abs(logH(s)-A*(exp(2*s)+exp(-2*s)-2)), E)
    for k in range(25):
        z = k*pi/48
        bound("compensated phase", abs(phase(z)+2*A*(1-cos(2*z))), E)
    R = 3*logH(t)+logH(-2*t)
    bound("golden cancellation", abs(R+2*phase(pi/2)), 6*E)
    bound("quartet moment", log1p(t*t*V/8), R)
    return V, phase, E


if __name__ == "__main__":
    for _ in range(750):
        v = sorted(2*x for x in rng.sample(range(-28, 29), rng.randint(1, 14)))
        w = [rng.randrange(1, 22) for _ in v]
        general(v, w)
    for k in (1, 2, 5, 50, 100):
        general([-8*k, 0, 8*k], [1, 10**8, 1])
    for k in range(6, 34):
        L, M = 2**k, .1
        m = 1/L
        u = (m/M)**2
        for N in (L, L*L):
            V, f, e = bernoulli(L, N, m)
            W, g, d = bernoulli(L, N, M)
            K = 2*N*M*M/L
            bound("probe coefficient", K, (d-g(pi/2))/2)
            bound("target rate", t*t*V, 64*(u*K+e))
            if V <= 1:
                bound("converse", u*K, e/2+V)
            if g(pi/2) >= -1:
                bound("probe floor", t*t*V, 16*(u*(2+2*d)+4*e))
            if N == L*L:
                # Rare at the target, diverging variance at the probe.
                bound("escape", L*M*M*30, W)
                bound("too slow", 30*L*m*m, V)
                bound("rare", V, 32/L)
                bound("probe loss", g(pi/2), -3*L*M*M)
            else:
                bound("bounded", V, 32*m*m)
                bound("bounded probe", W, 32*M*M)
    print("PASS", sum(stats.values()), "checks", dict(stats))
