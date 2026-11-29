"""Certified effect of sharing only the temporal origin between two Ward histories."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from replay_complete_curve import mean_curve
from replay_mass_curve import add, evaluate, mul_const, read_curves, records, ward

HERE = Path(__file__).resolve().parent
F = Fraction


def transition(independent, shared, sign):
    # Orient the independent value positively. If the second endpoint is
    # negative, theta = a/(a+b) for the two positive magnitudes a and b.
    a = mul_const(independent, sign)
    signed_shared = mul_const(shared, sign)
    assert a[0] > 0
    if signed_shared[0] > 0:
        return None
    assert signed_shared[1] < 0
    b = (-signed_shared[1], -signed_shared[0])
    return a[0]/(a[0]+b[1]), a[1]/(a[1]+b[0])


def check(side, seed, sweeps, filename, origins, num_sign, den_sign, num_band, den_band):
    path = HERE / filename
    if side == 48:
        assert sha256(path.read_bytes()).hexdigest() == (
            "83eda0d6393b987d6ee69cc0fae3821b70ad2c9f32c9cb124f194617f94047a4")
    prices = json.loads((HERE / "surface_prices.json").read_text())[f"c{side}0s{sweeps}"]
    first, *_, last = prices.splitlines()
    assert tuple(map(int, first.split()[1:5])) == (side, seed, 0, sweeps)
    tag, iteration, floor, field_label, digest = last.split()
    assert (tag, iteration, field_label) == ("surface_price", "32", "untranslated_sha256")
    assert F(float.fromhex(floor)) > F(5, 8)
    for sha, row in records(path, True):
        assert sha.decode() == digest
        gap = F(float.fromhex(row.splitlines()[0].split()[-1].decode()))
        assert gap - F(1, 2592) > F(1, 1024)
    curves = read_curves(path, require_digest=True)
    assert set(curves) == {(side, seed, 0, sweeps, j) for j in origins}
    ordered = [curves[side, seed, 0, sweeps, j] for j in origins]
    mean = mean_curve(ordered)
    factor = F(80, side**5)
    tail = F(6 * side**4, 80) * factor**6 / (1-factor)
    assert 0 < tail < 1
    radius = F(1, 2**40)
    assert 2*576*1024*tail/(1-tail) < radius
    for i in range(64):
        cell = (F(i, 32)-1, F(i+1, 32)-1)
        def projections(curve):
            return [add(interval, (-radius, radius)) for interval in evaluate(curve, cell)]
        independent = ward(projections(mean))
        synchronized = [ward(projections(curve)) for curve in ordered]
        for row, sign, band in ((0, num_sign, num_band), (1, den_sign, den_band)):
            averaged = tuple(sum(pair[row][end] for pair in synchronized)/len(ordered)
                             for end in range(2))
            enclosure = transition(independent[row], averaged, sign)
            if band is None:
                assert enclosure is None
            else:
                assert band[0] < enclosure[0] <= enclosure[1] < band[1]
    print(f"N={side}, {len(ordered)} temporal origins and all 64 mass cells passed.")


if __name__ == "__main__":
    check(36, 16000320, 8, "complete_cold36.xz", range(36), -1, -1,
          (F(39, 10000), F(42, 10000)), None)
    check(42, 19290420, 16, "cold42_sixteen.xz", range(42), -1, 1,
          (F(7, 100), F(39, 500)), None)
    check(48, 19290480, 16, "cold48_fourteen_origins.xz",
          (0, 1, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20), 1, 1,
          (F(49, 100), F(55, 100)), (F(19, 500), F(1, 25)))
