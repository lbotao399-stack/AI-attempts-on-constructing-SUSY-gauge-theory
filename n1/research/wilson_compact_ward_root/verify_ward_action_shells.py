"""Replay the compact sign input and the finite flux checks for the Wilson action shells."""

from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import subprocess

from mpmath import iv


SOURCE = "7edf83203d21f2ba98f3566d86c5d56dca80c5e4"
THERMAL = (
    "n1/research/openai_november_reproduction_20261201/"
    "majorana_elimination/check_finite_thermal_negative_ward.py"
)
PLANES = tuple(combinations(range(4), 2))


def link_phase(site, axis, period):
    # Units are one plaquette flux, modulo N^2. Each plane contributes
    # its Landau-gauge transverse link and its periodic seam correction.
    phase = sum(site[i] for i in range(axis))
    if site[axis] == period - 1:
        phase -= period * sum(site[i] for i in range(axis + 1, 4))
    return phase


def shift(site, axis, period):
    following = list(site)
    following[axis] = (following[axis] + 1) % period
    return following


def check_flux(period):
    # Within each pair of seam flags the plaquette formula is affine.
    for site in product((0, 1, period - 2, period - 1), repeat=4):
        for i, j in PLANES:
            phase = (link_phase(site, i, period)
                     + link_phase(shift(site, i, period), j, period)
                     - link_phase(shift(site, j, period), i, period)
                     - link_phase(site, j, period))
            assert phase % (period ** 2) == 1
            if period % 2 == 0:
                # The uncorrected sign field is periodic at even N.
                parity = (sum(site[:i]) + sum(shift(site, i, period)[:j])
                          - sum(shift(site, j, period)[:i]) - sum(site[:j]))
                assert parity % 2 == 1
    if period % 2:
        n = period ** 2
        assert (n - 1) % 2 == 0
        assert 6 * n*n * (1 - iv.cos(iv.pi / n)) < 3 * iv.pi**2


def main():
    iv.dps = 42
    root = Path(__file__).resolve().parents[3]
    script = subprocess.check_output(["git", "show", SOURCE + ":" + THERMAL], cwd=root)
    source = {"__name__": "pinned_thermal_ward"}
    exec(compile(script, THERMAL, "exec"), source)
    expected = {36: (119536912, 119536913), 39: (-25175538, -25175537),
                42: (-121447230, -121447229), 45: (-187564774, -187564773)}
    brackets = {39: (-360841, -360839), 42: (-265250, -265247),
                45: (-199450, -199447)}
    for period, bounds in expected.items():
        check_flux(period)
        cap = iv.mpf([-1, 1]) / 2592
        _, den_cap, _, _, slope = source["thermal_ward"](
            period, cap, compact_holonomy=True, with_ratio_slope=True)
        assert den_cap > iv.mpf(18)/100 and slope > iv.mpf(1)/2
        _, denominator, ratio, _ = source["thermal_ward"](
            period, Fraction(-1, 2592), compact_holonomy=True)
        assert denominator > 0
        assert source["rational_enclosure"](ratio, 10 ** 12) == bounds
        if period in brackets:
            left, right = brackets[period]
            for endpoint, sign in ((left, -1), (right, 1)):
                num, _, _, _ = source["thermal_ward"](
                    period, Fraction(endpoint, 10**9), compact_holonomy=True)
                assert sign*num > 0
        print(f"N={period}: compact ratio x 10^12 in {bounds}; periodic flux verified",
              flush=True)
    vertices = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    cross_squared = [1 - Fraction(sum(a*b for a, b in zip(v, w)), 3) ** 2
                     for v, w in combinations(vertices, 2)]
    assert 4 * (6 - sum(cross_squared)) == Fraction(8, 3)
    print("Odd reflection: vanishing positive odd moments at N=39,45:",
          *((n*n - 1)//2 for n in (39, 45)))


if __name__ == "__main__":
    main()
