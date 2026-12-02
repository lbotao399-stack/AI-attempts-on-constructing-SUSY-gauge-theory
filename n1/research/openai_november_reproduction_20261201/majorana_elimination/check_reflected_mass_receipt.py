"""Replay the scalar-tangent receipt and the three positive mass offsets."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


def check_interpolation():
    # In units of the target displacement from d, test a basis of quadratics.
    offsets = (0, -1, -2)
    weights = (3, -3, 1)
    for degree in range(3):
        assert sum(w * x**degree for w, x in zip(weights, offsets)) == 1
    # At m=-d these are the three masses in units of d.
    assert tuple(1 - 2*x for x in offsets) == (1, 3, 5)


def replay():
    here = Path(__file__).resolve().parent
    driver = here / "check_reflected_scalar_tangent.py"
    lines = (here / "reflected_scalar_tangent_receipt.txt").read_text().splitlines()
    assert lines[0].split() == [driver.name, sha256(driver.read_bytes()).hexdigest()]
    assert lines[1].split() == [
        "b08_reflected_nodes.py",
        "d3c59e66068d16b4556aa4d2163386f7b4520210414012955635239112f27b66",
    ]
    assert lines[2] == "job 6077854" and len(lines) == 11
    previous_lower, previous_upper = Fraction(3, 4), Fraction(3)
    for n, values, bounds in zip((128, 512, 1024, 2048), lines[3::2], lines[4::2]):
        grid, lower, upper = values.split()
        lower, upper = Fraction(lower), Fraction(upper)
        assert int(grid) == n and previous_lower <= lower <= upper <= previous_upper
        assert bounds == f"{10**9*lower//1} <= 10^9 A <= {-((-10**9*upper)//1)}"
        previous_lower, previous_upper = lower, upper
    assert lines[-1] == "1408089882 <= 10^9 A <= 1408090349"
    rerun = subprocess.check_output([sys.executable, "-IB", driver, "128"], text=True)
    assert rerun.splitlines() == lines[3:5]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check_interpolation()
    replay()
    print("Three positive mass offsets, four directed intervals and exact 128-cell replay passed.")
