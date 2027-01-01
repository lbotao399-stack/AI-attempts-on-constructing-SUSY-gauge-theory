"""Independent momentum-space checks of the AP stencil and truncation estimate.

Use commuting holonomies on even boxes. The normalized Taylor degree is
twice a sum of Bernoulli variables in these fixtures. Work in log space.
"""

from math import floor, log
import numpy as np


def require(ok, label):
    if not ok:
        raise SystemExit("FAIL " + str(label))


def modes(n, kind):
    ap = (2*np.arange(n)+1)*np.pi/n
    momenta = np.stack(np.meshgrid(*([ap]*4), indexing="ij"), axis=-1).reshape(-1, 4)
    angles = np.array([[0.]*4, [np.pi]*4, [.43, .61, -1.2, 2.1]])[kind]
    q = np.concatenate([momenta+i*angles/n for i in (-1, 0, 1)])
    kin = np.sum(np.sin(q)**2, axis=1)
    scalar = 3-np.sum(np.cos(q), axis=1)
    h = np.sqrt(scalar**2+kin)
    require(h.min() > .5 and h.max() < 7.5, "sign support")
    diff = 4*kin.mean()
    if n == 2:
        require(abs(diff-16) < 1e-12, "coincident neighbor control")
        return None
    require(abs(diff-8) < 1e-11, "eight disjoint neighbors")
    lam = (1+scalar/h)/2
    require(np.all((lam >= 0) & (lam <= 1)), "normal spectrum")
    require(np.count_nonzero(lam == 0) == (2 if kind == 1 else 0), "exact flat rank")
    require(4*sum(1-lam) >= 24*n**4/199, "ultraviolet deficit")
    # The AP free momenta give an independent scale check for the
    # smallest singular value at the untwisted identity.
    if kind == 0:
        require(lam.min()**.5 > .01/n, "identity gap")
    return lam


def lower_tail(x, d):
    # A log-domain recurrence for the exact Bernoulli convolution truncated
    # above d. A unit-probability event shifts the retained array exactly.
    values = np.full(d+1, -np.inf)
    values[0] = 0.
    for p in x:
        if p == 0:
            continue
        if p == 1:
            values[1:] = values[:-1]
            values[0] = -np.inf
            continue
        values[1:] = np.logaddexp(values[1:]+np.log1p(-p), values[:-1]+log(p))
        values[0] += np.log1p(-p)
    return np.logaddexp.reduce(values)


def scan(n, kind):
    lam = modes(n, kind)
    ans = []
    a = 4/n
    for m in sorted(set((a**1.5, a, .62))):
        factors = lam+m*m*(1-lam)
        occ = m*m*(1-lam)/factors
        require(4*occ.sum() >= 24*m*m*n**4/199, "count floor")
        logratio = np.log1p(3*occ/(4-3*occ)).sum()
        width = n**4*m*m/100
        require(logratio >= 6*n**4*(m*m-(m/2)**2)/199, "partition floor")
        require(logratio >= 2*width, "width comparison")
        d = floor(width)
        total = lower_tail(occ, d//2)
        require(total <= d*log(2)-logratio+2e-10 and total <= -width, "Taylor tail")
        ans.append((occ.sum(), d, total))
    require(ans == sorted(ans), "stochastic order")
    return ans


def run():
    modes(2, 0)
    cases = [row for n in (4, 6, 8, 10, 12) for kind in range(3) for row in scan(n, kind)]
    finite = [w for w in cases if np.isfinite(w[2])]
    require(len(finite) < len(cases), "empty lower-tail control")
    print("PASS", len(cases), "flat occupation laws on five even boxes,",
          "maximum cutoff", max(t[1] for t in cases),
          "largest finite log share", round(float(max(t[2] for t in finite)), 5))


if __name__ == "__main__":
    run()
