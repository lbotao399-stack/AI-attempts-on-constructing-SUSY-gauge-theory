"""Optional finite cross-check. Run from a clean checkout with python3 -I -B.

Only the in-process values of the original probes change. The bare U01
Weyl slots and the dotted change are also checked exactly in FrameChange.
"""
from hashlib import sha256
import importlib.util
from pathlib import Path

import numpy as np


ORIGINAL = Path(__file__).resolve().parent.parent / "overlap_adjoint_20261205"
HASHES = {
    "physical_charges": "18348f648fd0fb5e5bbd8278a6745343797f134383c92e9c8993de57e4851eea",
    "supercharge_action": "27ab17c23b5942409ca77e8d41b758a3920a72b1ce2da7589766c1aeb9514187",
    "supercurrent_separated": "f0af4755166efc563e48a5fecd866afe3507765b60e40dc4cd2a5006b4c5cad0",
    "composite_step": "f0cd02e6ee3696170d10ca3f369fdef7a1364adb0ea6d36ed19449a6dea7506f",
}


def load_probe():
    if not __debug__:
        raise RuntimeError("the upstream checks need Python assertions enabled")
    paths = {k: ORIGINAL / f"check_overlap_{k}_dec25.py" for k in HASHES}
    for key, path in paths.items():
        if sha256(path.read_bytes()).hexdigest() != HASHES[key]:
            raise ValueError(f"source drift in {path.name}")
    spec = importlib.util.spec_from_file_location("physical", paths["physical_charges"])
    probe = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(probe)
    return probe


def check_two_points(p):
    """Differentiate the unreduced two-point function in all four axes."""
    def current(x):
        return 3 * np.einsum("abcd,bij,jk,dlk->acil", p.curvatures(x),
                             p.GAMMA, p.spinors(x), p.GAMMA, optimize=True)

    rng = np.random.default_rng(20261230)
    worst = 0.0
    for x in [np.eye(4)[3], *rng.normal(size=(24, 4))]:
        radius = np.linalg.norm(x)
        k = p.spinors(x)[:2, 2:]
        scalar = 3 * (-k[0, 0] * k[1, 1] + k[0, 1] * k[1, 0])
        assert np.isclose(scalar * radius**6, -3, rtol=1e-13, atol=1e-13)
        delta = radius * 1e-5
        div = sum((current(x + delta * e)[a] - current(x - delta * e)[a]) / (2 * delta)
                  for a, e in enumerate(np.eye(4)))
        # Max absolute error in units of the nonzero component.
        error = np.max(np.abs(div * radius**8 / 72 + p.TIMES))
        assert np.isfinite(error) and error < 1e-7
        worst = max(worst, error)
    return worst


def run(label, sign):
    p = load_probe()
    eps = np.array([[0, 1], [-1, 0]])
    u01 = np.kron(np.diag([-1, 1]), eps)
    assert np.array_equal(p.CHARGE, -u01)
    assert p.base.PLUS == [0, 1] and p.base.MINUS == [2, 3]

    # Update the reflection, inverse, propagator and translation frame together.
    p.CHARGE = p.base.CHARGE = sign * u01
    p.BACK = p.base.BACK = -p.CHARGE
    p.SPIN = p.CHARGE @ p.GAMMA[3]
    p.TIMES = p.GAMMA @ p.BACK
    assert np.array_equal(p.CHARGE @ p.BACK, np.eye(4))
    tm = np.array([np.eye(2)] + [-1j * s for s in p.base.base.step.SIGMA])
    assert np.array_equal(p.TIMES[[3, 0, 1, 2], :2, 2:] @ eps, sign * tm)

    diff = check_two_points(p)
    print(f"{label}: 25 scalar pairs and divergences, max scaled error {diff:.6g}", flush=True)
    rng = np.random.default_rng(20261225)
    p.check_positive()
    p.check_letters(rng)
    p.check_algebra(rng)
    p.check_sign(rng)
    first, second = p.base.check_free_algebra()
    assert np.isclose(-first * second, p.C0, rtol=2e-6)
    worst = p.check_nested(rng)
    assert np.isfinite(worst) and worst < .02
    print(f"{label}: coefficients {first:.9g} {second:.9g}, "
          f"c0={p.C0:.9g}, nested relative error {worst:.6g}", flush=True)


if __name__ == "__main__":
    print(f"NumPy {np.__version__}, finite free tests only", flush=True)
    run("gamma4 gamma2", -1)
    run("chargeSpin", 1)
