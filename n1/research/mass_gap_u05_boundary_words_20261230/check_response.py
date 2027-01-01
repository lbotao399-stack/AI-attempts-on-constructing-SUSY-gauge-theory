"""Test the sign and normalization of the grouped surface response."""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
import numpy as np


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


def bands(d):
    raw = np.ones(d+1)
    for k in range(1, d+1):
        raw[k] = raw[k-1]*(1-1.5/k)
    raw *= (7/8)**np.arange(d+1)
    weights = -np.correlate(raw, raw, mode="full")[d+1:]
    require(np.all(weights >= 15/64*abs(raw[1:])), "lower band")
    require(np.all(weights <= abs(raw[1:])*(1+1e-12)), "upper band")
    require(weights @ np.arange(2, d+2) <= 4, "area-weighted norm")
    return raw, weights


def scan(n, angles, u, d):
    # Flat commuting SU(2) holonomies with adjoint momenta shifted by 0,+-2 theta.
    p = (2*np.array(list(product(range(n), repeat=4))) + 1)*np.pi/n
    p = np.vstack((p, p+2*angles, p-2*angles))
    x = 3-np.cos(p).sum(axis=1)
    h = np.sqrt(x**2+(np.sin(p)**2).sum(axis=1))
    e = np.tanh(u*h)
    soft = (1+e*x/h)/2
    z = soft**2+e**2*(1-(x/h)**2)/4
    pf = np.log(z).sum()
    log = np.logaddexp(0, 2*u*h).sum()+np.logaddexp(0, -2*u*h).sum()
    modes = 4*np.polynomial.chebyshev.chebvander((113/4-h*h)/28, d).sum(axis=0)
    raw, _ = bands(d)
    rank = np.arange(d+1)
    coefficient = np.correlate(raw, raw, mode="full")[d:]
    coefficient[1:] *= 2
    action = 2*u*(coefficient @ modes)
    edge = modes * np.minimum(1., 4*(rank+1)/n)
    interior = (modes-edge)/2
    total = 2*u*(coefficient @ edge)
    bulk = 2*u*(coefficient @ interior)
    require(abs(action-total-2*bulk) < 1e-8, "double absorption")
    require(abs(total) <= 1536*u*n**3, "area bound")
    # Normalized scalar probe. Marking it is independent from changing
    # the action, and the covariance is in the actual path orientation.
    mark = np.cos(n*angles[1]) + 2*(soft/z-1).mean()
    return pf+log-action, total, mark, edge


def prob(logw):
    y = np.exp(logw-logw.max())
    return y/y.sum()


def response(n, u, d, hol, offset):
    scan_rows = [scan(n, h, u, d) for h in hol]
    initial, surface, mark = np.array([r[:3] for r in scan_rows]).T
    initial += offset
    surface -= surface.mean()
    data = np.array([r[3] for r in scan_rows])
    data -= data.mean(axis=0)
    grid, weight = np.polynomial.legendre.leggauss(96)
    impact = np.zeros(d+1)
    for x, w in zip(grid, weight):
        p = prob(initial+surface*(1+x)/2)
        impact += w/2 * (p*(mark-p@mark)) @ data
    require(abs(impact[0]) < 1e-11, "constant mode")
    end = (prob(initial+surface) - prob(initial)) @ mark
    raw, band = bands(d)
    ij = np.abs(np.subtract.outer(np.arange(d+1), np.arange(d+1)))
    raw_value = 2*u*raw @ impact[ij] @ raw
    grouped = -4*u*band @ impact[1:]
    require(abs(end-grouped) < 1e-9 and abs(grouped-raw_value) < 1e-10,
            ("covariance and grouping", n, u, d, end, grouped, raw_value))
    budget = max(0., max(-impact[1:]/np.arange(2, d+2))/(4*n**3))
    require(grouped <= 64*u*n**3*budget + 1e-10, "negative budget")
    return end


def run():
    rng = np.random.default_rng(240110)
    for d in (0, 1, 2, 16, 31, 128, 257):
        raw, w = bands(d)
        # Discarding the sign would demand a strictly positive budget for
        # these data, although the one-sided theorem works with zero.
        if d:
            require(-4*w @ np.arange(2, d+2) < 0, "orientation")
    hol = np.vstack((np.zeros(4), rng.uniform(-.45, .45, size=(10, 4))))
    offset = rng.normal(size=len(hol))
    tests = [response(n, u, d, hol, offset) for n in (4, 12)
             for u, d in ((0., 3), (.4, 1), (.6, 9), (1., 17), (1.5, 26))]
    require(max(map(abs, tests)) > 1e-4, "trivial response fixture")
    print(f"PASS {len(tests)} path integrals, 7 spectral bands, peak response {max(map(abs, tests)):.4g}")


if __name__ == "__main__":
    run()
