"""Enclose the derivative of the odds-root ratio using the two spin traces."""
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path
import sys

RECEIPTS = Path(__file__).resolve().parents[1] / "physical_period"
sys.path.insert(0, str(RECEIPTS))
from replay_complete_curve import mean_curve
from replay_heavy_orbit import center_error, enclose, load_field, mass_coefficients, matched_price
from replay_mass_curve import add, cross, evaluate, minus, mul_const, parse_curve, read_duals, records
from replay_transverse_cap import coefficients, value as evaluate_odds

ZERO = (F(0), F(0))
ONE = (F(1), F(1))


class Jet:
    """An interval for the value and one partial derivative."""

    def __init__(self, value, derivative=ZERO):
        self.value = value
        self.derivative = derivative

    def __add__(self, other):
        return Jet(add(self.value, other.value), add(self.derivative, other.derivative))

    def __sub__(self, other):
        return Jet(minus(self.value, other.value), minus(self.derivative, other.derivative))

    def __mul__(self, other):
        derivative = add(cross(self.value, other.derivative), cross(self.derivative, other.value))
        return Jet(cross(self.value, other.value), derivative)


def coefficient_jets(values):
    t, u, s, v, T, U, S, V, dt, du, ds, dv, dT, dU, dS, dV = values
    a = v*t - s*u
    b = v*T - s*U + V*t - S*u
    c = V*T - S*U
    da = dv*t + v*dt - ds*u - s*du
    db = dv*T + v*dT - ds*U - s*dU + dV*t + V*dt - dS*u - S*du
    dc = dV*T + V*dT - dS*U - S*dU
    return a, b, c, da, db, dc


def projective(values):
    a, b, c, da, db, dc = coefficient_jets(values)
    term = a*c*db
    return term + term - b*(da*c + a*dc)


def half_errors(raw, dual, half):
    # parse_curve sums the certified projected errors separately by spin column.
    # Zeroing errors in the other two columns gives their exact complement.
    lines = []
    for line in raw.splitlines():
        words = line.split()
        if words[0] == b"mass_term" and int(words[1]) // 2 != half:
            words[3:5] = [b"0x0p+0", b"0x0p+0"]
        lines.append(b" ".join(words))
    _, (_, errors, slopes) = parse_curve(b"\n".join(lines), dual)
    return errors, slopes


def read_field(path, identity, digest, duals):
    all_origins = {(*identity, j) for j in range(39)}
    if duals is not None:
        assert set(duals) == all_origins
    originals = {}
    error = {(order, channel, half): F(0)
             for order, channel, half in product(range(2), (1, 2), range(2))}
    for sha, raw in records(path, True):
        header = raw.splitlines()[0].split()
        key = tuple(map(int, header[1:-1]))
        gap = F(float.fromhex(header[-1].decode()))
        assert sha.decode() == digest and gap - F(1, 2592) > F(1, 1024)
        assert key in all_origins and key not in originals
        dual = None
        if duals is not None:
            dual_sha, dual_gap, dual = duals[key]
            assert (sha, gap) == (dual_sha, dual_gap)
        full_key, originals[key] = parse_curve(raw, dual)
        assert key == full_key
        for half in range(2):
            bounds = half_errors(raw, dual, half)
            for order, channel in product(range(2), (1, 2)):
                error[order, channel, half] += bounds[order][channel] / 39
    assert set(originals) == all_origins
    average = mean_curve(list(originals.values()))
    for order, channel in product(range(2), (1, 2)):
        assert sum(error[order, channel, h] for h in range(2)) == average[order + 1][channel]
    return average, error


def magnitude(interval):
    return max(map(abs, interval))


def check_strips(curves, center):
    strips = [
        ((F(1, 10), F(3, 10)), [(-4692, -4393), (9508, 9988), (134194, 242957), (59951, 83045)]),
        ((F(3, 2), F(2)), [(3903, 5327), (-44860, -42130), (541527, 815213), (-124806, -68108)]),
    ]
    for j in range(32):
        cell = F(j, 16) - 1, F(j + 1, 16) - 1
        rows = [[enclose(v, radius[0]) for v in evaluate(curve, cell)]
                for curve, radius in zip(curves, center, strict=True)]
        p = coefficients(*rows, 4)
        d = coefficients(*rows, 0)
        for strip, limits in strips:
            intervals = [evaluate_odds(p, (r, r)) for r in strip]
            intervals.extend([evaluate_odds(d, strip), add(p[1], mul_const(cross(strip, p[2]), 2))])
            for (lo, hi), (lower, upper) in zip(intervals, limits, strict=True):
                assert lower < lo*10**18 <= hi*10**18 < upper


def check_heavy(rows):
    (c, b, a), (f, e, d) = mass_coefficients(*rows)
    matrix = [[a, b, c, ZERO], [ZERO, a, b, c], [d, e, f, ZERO], [ZERO, d, e, f]]
    total = ZERO
    for perm in permutations(range(4)):
        term = ONE
        for i, j in enumerate(perm):
            term = cross(term, matrix[i][j])
        inversions = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        total = add(total, mul_const(term, (-1)**inversions))
    assert -20504245107 < total[0]*10**40 <= total[1]*10**40 < -20504176587


def certify():
    meta = json.loads((RECEIPTS / "heavy_orbit_rows.json").read_text())
    prices = json.loads((RECEIPTS / "surface_prices.json").read_text())
    inputs = [
        ("complete_cold39.xz", (39, 16000322, 0, 8), "39c8",
         read_duals(RECEIPTS / "cold39_eight_duals.xz")),
        ("cold39_fortyeight.xz", (39, 17102100, 0, 48), "39c48", None),
    ]
    curves = []
    errors = []
    center = []
    heavy = []
    for name, identity, label, duals in inputs:
        digest = meta[label]["field"]
        curve, halves = read_field(RECEIPTS / name, identity, digest, duals)
        curves.append(curve)
        errors.append(halves)
        center.append([center_error(prices, identity, digest, bound)
                       for bound in (576*1024, F(576*1024**2, 2592))])
        heavy.append(load_field(meta[label], matched_price(prices, identity, digest), identity,
                                center_error(prices, identity, digest, 288*39)))
    check_strips(curves, center)
    check_heavy(heavy)

    result = []
    for j in range(128):
        cell = F(j, 64) - 1, F(j + 1, 64) - 1
        box = []
        for order, field in product(range(2), range(2)):
            rows = evaluate(curves[field], cell, derivative=bool(order))
            box.extend(enclose(row, center[field][order]) for row in rows[2:6])
        a, b, c, *_ = coefficient_jets([Jet(value) for value in box])
        for interval, low, high in ((a.value, -14, -12), (b.value, 91, 95), (c.value, -56, -52)):
            assert low < interval[0]*10**15 <= interval[1]*10**15 < high
        midpoints = [((lower + upper)/2,)*2 for lower, upper in box]
        value = projective([Jet(mid) for mid in midpoints]).value
        partials = []
        for axis in range(len(box)):
            arguments = [Jet(v, ONE if i == axis else ZERO) for i, v in enumerate(box)]
            partials.append(projective(arguments).derivative)
        radius = F(0)
        for order, field, channel in product(range(2), range(2), (1, 2)):
            i = 8*order + 4*field + 2*(channel - 1)
            plus, negative = (errors[field][order, channel, h] for h in range(2))
            radius += magnitude(add(partials[i], partials[i + 1]))*plus
            radius += magnitude(minus(partials[i], partials[i + 1]))*negative
            for index in (i, i + 1):
                independent = (box[index][1] - box[index][0])/2 - plus - negative
                assert independent >= 0
                radius += magnitude(partials[index])*independent
        result.append(enclose(value, radius))
    lower = min(pair[0] for pair in result)*10**45
    upper = max(pair[1] for pair in result)*10**45
    assert 6 < lower <= upper < 37
    print("All 128 cells and 78 origins passed; 6 < 10^45 J < 37.")


if __name__ == "__main__":
    certify()
