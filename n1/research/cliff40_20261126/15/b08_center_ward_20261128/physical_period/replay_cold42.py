"""Recover both signed Ward products on the full measured period-42 orbit."""
from fractions import Fraction
import json
from pathlib import Path

from replay_complete_curve import mean_curve
from replay_mass_curve import add, evaluate, num_tangent, read_curves, records, ward

HERE = Path(__file__).resolve().parent


def check():
    side = 42
    field = (side, 19290420, 0, 16)
    archive = HERE / "cold42_sixteen.xz"
    prices = json.loads((HERE / "surface_prices.json").read_text())["c420s16"].splitlines()
    assert tuple(map(int, prices[0].split()[1:5])) == field
    tag, rounds, bound, label, digest = prices[-1].split()
    assert (tag, rounds, label) == ("surface_price", "32", "untranslated_sha256")
    assert Fraction(float.fromhex(bound)) > Fraction(3, 4)
    assert {sha.decode() for sha, _ in records(archive, True)} == {digest}
    for _, raw in records(archive, True):
        gap = float.fromhex(raw.splitlines()[0].split()[-1].decode())
        assert Fraction(gap) - Fraction(1, 2592) > Fraction(1, 1024)
    curves = read_curves(archive, require_digest=True)
    assert set(curves) == {(*field, j) for j in range(side)}
    curve = mean_curve(list(curves.values()))

    q = Fraction(80, side**6)
    exponent = Fraction(6 * side**4, 80) * q**6 / (1 - q)
    assert 0 < exponent < 1
    center_probability = exponent / (1 - exponent)
    assert center_probability < Fraction(1, 10**40)
    # This single radius covers both values and derivatives in x = 2592m.
    radius = 2 * 576 * 1024 * center_probability
    assert Fraction(1024, 2592) < 1
    for j in range(64):
        cell = (Fraction(j, 32) - 1, Fraction(j + 1, 32) - 1)
        rows = [add(v, (-radius, radius)) for v in evaluate(curve, cell)]
        derivatives = [add(v, (-radius, radius)) for v in evaluate(curve, cell, True)]
        num, den = ward(rows)
        assert -Fraction(348, 10**17) < num[0] <= num[1] < -Fraction(315, 10**17)
        assert Fraction(28, 10**15) < den[0] <= den[1] < Fraction(30, 10**15)
        assert -Fraction(121, 1000) < num[0] / den[0]
        assert num[1] / den[1] < -Fraction(111, 1000)
        slope = num_tangent(rows, derivatives)
        assert Fraction(1, 10**17) < slope[0] <= slope[1] < Fraction(7, 10**17)
    print("42 origins, one field digest, all center lifts, and 64 closed mass cells passed.")
    print("-121/1000 < P/delta < -111/1000; numerator strictly increasing.")


if __name__ == "__main__":
    check()
