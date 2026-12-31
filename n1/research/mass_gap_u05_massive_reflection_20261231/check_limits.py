"""A normalized finite sum probes the sign, weights and subtraction of the response.

This independent quadrature has no claim to evaluate the lattice gauge law.
The last two controls exercise order of quantifiers on elementary sequences.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np


def require(ok, why):
    if not ok:
        raise SystemExit("FAIL " + why)


def weights(d, u):
    # Coefficients of (1-7z/8)^(1/2), then the autocorrelation.
    w = [1.]
    for j in range(1, d+1):
        w.append(w[-1]*(7/8)*(j-1.5)/j)
    w = np.array(w)
    result = 2*u*np.correlate(w, w, "full")[d:]
    result[1:] *= 2.
    require(np.all(result[1:] < 0.), "sign of the positive ranges")
    return result


def signed():
    worst = signal = shift = missing = 0.
    roots, gau = np.polynomial.legendre.leggauss(40)
    rng = np.random.default_rng(419)
    for d in (1, 4, 9, 20, 60):
        for u in (0.25, 1., 1.5):
            price = weights(d, u)
            modes = rng.uniform(-0.25, 0.25, (d+1, 13))
            modes[0, :] = 3/32  # constant part cancels in the covariance
            surface = price@modes
            sea = rng.uniform(0.07, 1., 13)
            data = rng.normal(size=(13, 3, 3))+1j*rng.normal(size=(13, 3, 3))
            c = rng.normal(size=3)+1j*rng.normal(size=3)
            probe = np.einsum("i,xij,j->x", c.conjugate(), data, c).real

            def law(t):
                p = sea*np.exp(t*surface)
                return p/p.sum()

            p = np.stack([law((1+t)/2) for t in roots])
            avg = p@probe
            marked = p@(modes*probe).T
            response = gau@(marked-avg[:, None]*(p@modes.T))/2
            raw = gau@marked/2
            total = price@response
            delta = (law(1)-law(0))@probe
            wrong = price@raw
            constant = float(gau@((p@(probe*surface)) - avg*(p@surface))/2)
            shifted = probe+7
            check = gau@(p@(modes*shifted).T - (p@shifted)[:, None]*(p@modes.T))/2
            worst = max(worst, abs(total-delta), abs(total-constant), abs(response[0]))
            signal = max(signal, abs(delta))
            missing = max(missing, abs(wrong-delta))
            shift = max(shift, np.max(np.abs(check-response)))
            # A posteriori negative part is the smallest nonnegative
            # one-sided budget in this finite model.
            budget = max([0.]+[-response[k]/(k+1) for k in range(1, d+1)])
            upper = -sum((k+1)*price[k] for k in range(1, d+1))*budget
            require(delta <= upper+1e-11, "one-sided budget")
    require(max(worst, shift) < 2e-11, "normalized connected response")
    require(signal > 0.05 and missing > 0.05, "constant or missing-subtraction control")
    print(f"PASS 15 normalized responses, max error {worst:.3g}, scalar shift {shift:.3g}, "
          f"omitted-subtraction error up to {missing:.4g}")


def order():
    # For every fixed finite family of word indices the two readings
    # agree on all sufficiently large periods. Every fixed period has a
    # failing word. No conclusion about the interacting theory follows.
    def error(i, cutoff, word):
        return int(word > i) + 2**(-cutoff)
    for length in range(41):
        for i in range(length, length+60):
            require(max(error(i, 20, w) for w in range(length+1)) < 1e-5,
                    "fixed family")
            require(error(i, 40, i+1) >= 1, "mixed threshold")
    # No period chosen first is required to work for all heat slopes.
    good = [lambda l: l % 2 == 0, lambda l: l % 2 == 1]
    for i in range(100):
        require(all(any(g(v) for v in (i, i+1)) for g in good), "frequent slopes")
        require(not all(g(i) for g in good), "intersection fallacy")
    print("PASS fixed-family and disjoint frequent-slope controls")


if __name__ == "__main__":
    signed()
    order()
