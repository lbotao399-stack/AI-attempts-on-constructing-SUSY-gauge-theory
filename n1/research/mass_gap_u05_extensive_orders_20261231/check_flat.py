"""Exact seam and inverse checks plus a full free-dispersion enumeration.

We form the shift by its action on position columns. Momentum data for
the four-dimensional calculation are computed independently. Swapping
the seam to periodic is a negative control for the massless estimate.
"""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, log, prod
import numpy as np


def require(test, label):
    if not test:
        raise SystemExit("FAIL " + str(label))


def shift(n, seam):
    t = np.roll(np.eye(n, dtype=np.int64), -1, axis=0)
    t[-1, 0] = seam
    return t


def inverse_check(n):
    e = np.eye(n, dtype=np.int64)
    for seam in (-1, 1):
        t = shift(n, seam)
        power = np.linalg.matrix_power
        require(np.array_equal(t.T @ t, e), "shift isometry")
        require(np.array_equal(power(t, n), seam * e), "seam sign")
        two_diff = t - t.T
        undo = -sum(power(t, 2*j+1) for j in range(n//2))
        want = (1-seam)*e
        require(np.array_equal(undo @ two_diff, want), "telescoping inverse")
        require(np.array_equal(two_diff @ undo, want), "right inverse")
        require(np.linalg.norm(undo, 2) <= n/2+1e-11, "undo norm")
        sigma = np.linalg.svd(two_diff/2, compute_uv=False)
        if seam == 1:
            require(np.count_nonzero(sigma < 1.e-11) == 2, "periodic zeros")
        else:
            require(abs(min(sigma)-np.sin(np.pi/n)) <= 2.e-14, "AP gap")


def flat(n):
    # Each entry is one representative for the two signs of the momentum.
    ids = list(combinations_with_replacement(range(n//2), 4))
    weight = np.array([16*24//prod(factorial(c) for c in Counter(t).values())
                       for t in ids], dtype=np.int64)
    require(int(weight.sum()) == n**4, "full AP orbit count")
    p = np.pi*(2*np.asarray(ids)+1)/n
    q = np.sum(np.sin(p)**2, axis=1)
    w = 3-np.sum(np.cos(p), axis=1)
    en = np.sqrt(w*w+q)
    ss = .5*(1+w/en)
    require(min(q) > 0 and min(en) > .5 and max(en) < 7.5, "flat support")
    require(min(ss) >= (1/(32*n))**2 and max(ss) <= 1, "overlap floor")
    require(max(abs(4*ss*(1-ss)-q/en**2)) < 2.e-15, "skew normalization")
    # Twelve slots, then divide by four for the fourth power identity.
    vac_per_site = 3*np.dot(weight, np.log(ss))/float(n**4)
    require(-6*log(64*n) <= vac_per_site < 0, "vacuum floor")
    if n == 2:
        require(abs(min(ss)-(.5+1.5/np.sqrt(13))) < 1.e-15, "two-site spectrum")
    return np.sqrt(min(ss)), vac_per_site


def run():
    for n in range(2, 66, 2):
        inverse_check(n)
    # Odd size has an AP mode at pi. The inverse formula needs evenness.
    for n in (3, 5, 9):
        t = shift(n, -1)
        z = (-1)**np.arange(n)
        require(np.all((t-t.T) @ z == 0), "odd AP zero")
    for n in (2, 4, 6, 8, 12, 20, 32, 48, 64):
        gap, density = flat(n)
        print(f"n={n:2}  n*sigma={n*gap:.9f}  log |vac|/V={density:.9f}")
    require(abs(64*gap-np.pi) < .02, "asymptotic gap sanity check")
    print("PASS 32 exact even shifts, periodic controls, 3 odd controls, 9 AP boxes")


if __name__ == "__main__":
    run()
