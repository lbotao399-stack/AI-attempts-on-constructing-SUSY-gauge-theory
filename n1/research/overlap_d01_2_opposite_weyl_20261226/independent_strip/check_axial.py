"""Exact short propagation and a numerical AP diagnostic at illustrative sizes."""
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.integrate import quad

if not __debug__:
    raise RuntimeError("assertions required")


def exact():
    # The axial cosine power series uses (2-S-S^-1)/4 at each power.
    # Formal Laurent coefficients have denominator 4^p. Test the support,
    # the full cancellation and exclusion of all axial wraps.
    n = 864
    trial = Counter({0: 1})
    checks = 0
    for p in range(96):
        assert trial[p] == trial[-p] == (-1)**p
        assert sum(trial.values()) == int(p == 0)
        assert all(abs(k) <= p for k in trial)
        if 64*p < 7*n:
            for r in range(-(n//64), n//64+1):
                for x in [-n//8, n//8]:
                    assert all((k+r-x) % n for k in trial)
                    checks += 1
        nxt = Counter()
        for k, v in trial.items():
            nxt[k] += 2*v
            nxt[k+1] -= v
            nxt[k-1] -= v
        trial = nxt
    for m in [96, 288]:
        for M in [3, 9, 27]:
            # Exact centered digit composition and the two root shifts.
            widths = [0]
            for _ in range({3: 1, 9: 2, 27: 3}[M]):
                widths = [3*u+v for u in widths for v in (-1, 0, 1)]
            assert widths == list(range(-(M//2), M//2+1))
            n = m*M
            for r in [n//8, n//4]:
                assert all(1 <= r-e < n for e in range(-4*(M-1), 4*(M-1)+1))
            # Odd Fourier grid shifted by an adjoint angle pi in all axes.
            for j in (-1, 1):
                assert {(2*l+1+j) % (2*n) for l in range(n)} == set(range(0, 2*n, 2))
    # Guard in the sinc-power tail. Scaling leaves only 1/m.
    for m in range(2, 400):
        assert F(2*m, 8*m) == F(1, 4)
        assert F(8*m, 2*m-1) <= 6
    print("exact Laurent supports and excluded axial wraps", checks, "digit cases 6")


def numeric():
    for m, M in [(96, 3), (96, 9), (96, 27), (288, 27)]:
        n = m*M
        l = np.arange(-n//2+1, n//2+1)
        idx = n//2-1
        r = np.arange(-(n//64), n//64+1)
        # Samples of a smooth bump. Fourier synthesis uses a quasiperiodic
        # grid, not the neutral periodic momentum.
        u = 64*r/n
        f = np.exp(-1/np.maximum(1e-14, 1-u*u))
        eps = .0625
        k = (2*np.pi*l-eps)/n
        h = np.sin(k/2)
        x = n*abs(h)  # d=1
        assert np.count_nonzero(x <= 2*eps) == 1 and x[idx] < eps
        inv = 1/np.tan(k/2)
        assert np.max(abs(h*h*(1+inv*inv)-1)) < 2e-15
        sinc = np.sinc(M*k/(2*np.pi))/np.sinc(k/(2*np.pi))
        assert np.min(abs(sinc)*(1+abs(l))) > eps/(4*np.pi)
        # Half-symbol K and both AP charged directions. A plane amplitude
        # after one four-box map equals sinc^4/sqrt(n) per sqrt(wave).
        for j in (-1, 1):
            y = j*k
            p = y-j*(np.pi-eps)/n
            assert np.max(abs(np.exp(1j*p*n)+1)) < 1e-11
            assert np.max(abs(np.exp(1j*y*n)-np.exp(-1j*j*eps))) < 1e-11
            assert np.max(abs((-1j/np.tan(y/2))-(np.exp(1j*y)+1)/np.expm1(1j*y))/(1+abs(inv))) < 1e-12
        output = []
        for b in (1/8, 1/4):
            a = (-1j*inv/n)*sinc**8*np.exp(-1j*k*n*b)
            assert abs(a.sum()-2/np.expm1(-1j*eps)) < 2e-11
            assert abs(a[idx].real+sinc[idx]**8/n/np.tan(eps/(2*n))*np.sin(eps*b)) < 1e-13
            assert abs(a[idx].real+2*b) < .0001
            output.append(round(float(a[idx].real), 9))
        alpha = np.zeros(n)
        for a, b in zip(r, f):
            alpha += b/n*np.cos(k*a)
        assert alpha[idx] > .004
        # Trial of (17) in each full color channel, before truncating.
        # Discrete propagation at fixed physical time and synthesis at zero.
        phases = np.exp(1j*k*n/8)
        err = max(abs((alpha*phases*np.cos(t*x)).sum()) for t in [0, .004, .01, .02, .04])
        assert err < 1.e-11
        assert abs(alpha.sum()-np.exp(-1)) < 2.e-12
        print("AP m,M", m, M, "raw/wave", output, "short wave trial max", f"{err:.2e}",
              "low trial", round(alpha[idx], 8))


def plateau():
    # Test g_R by numerical integration, not a proof of constants.
    tau = 1.
    m = 3
    radius = 64*m/tau
    def kernel(u):
        return np.sinc(tau*u/(2*m*np.pi))**(2*m)
    norm, err = quad(kernel, -1.e3, 1.e3, limit=800)
    assert norm > 1 and err < 1.e-5
    guard = 2*(radius/8)*.25**(2*m)/(2*m-1)
    vals = []
    for ratio in (0., .5, .625, .75, .875, 1.):
        g, _ = quad(kernel, (ratio-.75)*radius, (ratio+.75)*radius, limit=800)
        vals.append(g/norm)
    assert np.max(abs(np.array(vals[:3])-1)) <= guard/norm+1.e-7
    assert abs(vals[3]-.5) <= guard/norm+1.e-7
    assert max(vals[4:]) <= guard/norm+1.e-7
    print("sinc plateau illustrative values", [round(v, 9) for v in vals])


if __name__ == "__main__":
    exact()
    numeric()
    plateau()
