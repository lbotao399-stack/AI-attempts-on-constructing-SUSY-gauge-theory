"""Probe the covariance identity on a finite atomic ensemble of flat AP holonomies."""
from pathlib import Path
import runpy

local = runpy.run_path(str(Path(__file__).with_name("check_local.py")))
np = local["np"]
require, plane, cut = (local[k] for k in ["require", "plane_waves", "cut"])
N = local["N"]
V = N ** 4


def read(theta, u, d):
    x, y, lam = plane(theta)
    h = np.tanh(u * lam)
    a = (1 + h * x / lam) / 2
    norm2 = a * a + h * h * y / (4 * lam ** 2)
    # Four spin eigenvalues in conjugate pairs. The oriented square root
    # has one factor norm2 for each colour and momentum.
    log_vac = np.log(norm2).sum()
    mass_response = 2 * (a / norm2 - 1).sum()
    log_scalar = .5 * (np.logaddexp(0, 2 * u * lam) + np.logaddexp(0, -2 * u * lam)).sum() * 2
    main = 2 * u * cut(lam, d).sum()
    remainder = log_scalar - main
    bound = 6 * V * (np.exp(-u) + 4 * u * local["RADIUS"] ** (d + 1))
    require(abs(remainder) <= bound + 1e-9, "log budget")
    source = np.cos(N * theta[1]) + 1j * mass_response / V
    return log_vac, log_scalar, main, remainder, source


def normalized(log_weight, values):
    w = np.exp(log_weight - log_weight.max())
    return w @ values / w.sum()


def run():
    rng = np.random.default_rng(193944)
    holonomies = np.vstack([np.zeros(4), rng.uniform(-.34, .34, size=(22, 4))])
    weights = rng.normal(size=len(holonomies))
    grid, quadrature = np.polynomial.legendre.leggauss(128)
    trials = []
    controls = []
    for u in [0., .08, .32, .63, 1.4, 2.7, 4.]:
        for d in sorted({1, 3, max(1, int(np.ceil(16 * u)))}):
            rows = [read(theta, u, d) for theta in holonomies]
            vacuum, scalar, main, residual = np.array([r[:4] for r in rows]).T
            obs = np.array([r[4] for r in rows])
            start = vacuum + residual + weights
            stop = vacuum + scalar + weights
            slope = main - main.mean()

            def response(t):
                data = start + t * slope
                return (normalized(data, obs * slope) -
                        normalized(data, obs) * normalized(data, slope))

            exact = normalized(stop, obs) - normalized(start, obs)
            integral = sum(w * response((1 + z) / 2) / 2 for z, w in zip(grid, quadrature))
            endpoint = normalized(start + slope, obs)
            trials.append(max(abs(integral - exact), abs(endpoint - normalized(stop, obs))))
            controls.append((abs(exact), abs(normalized(vacuum + weights, obs) -
                                              normalized(start, obs))))
    wrong = np.max(controls, axis=0)
    require(max(trials) < 1e-9 and min(wrong) > 1e-5, (max(trials), wrong))
    print(f"PASS {len(trials)} path comparisons, {len(holonomies)} flat holonomies, "
          f"{len(grid)} quadrature points, max error {max(trials):.3g}, "
          f"omitting response/residual reaches {wrong[0]:.3g}/{wrong[1]:.3g}")


if __name__ == "__main__":
    run()
