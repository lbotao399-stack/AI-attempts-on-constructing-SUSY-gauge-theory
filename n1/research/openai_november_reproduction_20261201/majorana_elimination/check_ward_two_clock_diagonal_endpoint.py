"""Rational interval replay of the two-clock diagonal Ward certificate at m=-1/2."""

import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
from pathlib import Path
from runpy import run_path


def load_inputs(directory):
    names = {
        "verify_wide_negative_thermal.py": "aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25",
        "verify_compact_uniform_matrix.py": "dca7ea276f08dd8bd98568edde28ec2736cd7a45fbf8603c6fe8cfb0097ac8a4",
    }
    for name, wanted in names.items():
        if hashlib.sha256((directory / name).read_bytes()).hexdigest() != wanted:
            raise ValueError(f"Wrong source file: {name}")
    return run_path(str(directory / "verify_compact_uniform_matrix.py"))


def certify(rows):
    ratios = []
    for spin, (early, late) in enumerate(rows):
        dom = spin
        first = early[dom]
        assert first.lower() > 0
        bounds = [v / first for v in (early[1 - dom], late[dom], late[1 - dom])]
        ratios.append([v.upper() for v in bounds])
    return ratios


def prefix(n, source):
    interval = source["Interval"]
    thermal = source["thermal"]
    pi = thermal.PI
    cs = []
    for j in range(n // 2 + 1):
        if j == 0 or 2 * j == n:
            cs.append(interval(0 if j == 0 else 2))
        else:
            cs.append(2 * thermal.sine_first_quadrant(pi * j / n) ** 2)
    rows = [[[interval(0), interval(0)] for _ in range(2)] for _ in range(2)]
    count = 0
    for modes in combinations_with_replacement(range(len(cs)), 3):
        mult = 6 // prod(factorial(k) for k in Counter(modes).values())
        mult *= prod(1 if j == 0 or 2 * j == n else 2 for j in modes)
        count += mult
        lags = (n // 3 - 1, n // 3 + 3)
        if modes == (0, 0, 0):
            for j, lag in enumerate(lags):
                zero = [
                    6 * interval(F(1, 2)) ** length / (n * (1 + interval(F(1, 2)) ** n))
                    for length in (lag, n - lag)
                ]
                for s in (0, 1):
                    rows[s][j] = [2 * zero[s] / 3, zero[1 - s] / 3]
            continue
        y = [cs[k] for k in modes]
        w = sum(y)
        a = F(1, 2) + w
        eps = ((a - 1) ** 2 + sum(v * (2 - v) for v in y)) / (2 * a)
        sf = (eps * (2 + eps)).sqrt()
        ef = 1 + eps + sf
        spin = (a - 1 - eps) / sf
        sg = (w * (2 + w)).sqrt()
        eg = 1 + w + sg
        cosines = [1 - z / 2 for z in y]
        electric = (1 + w / 2) * sum(c * 2 * (w - v) for c, v in zip(cosines, y))
        magnetic = sum(
            cosines[i] * cosines[j] * 2 * (y[i] + y[j])
            for i, j in combinations(range(3), 2)
        )
        prefactor = mult / (4 * a * sg * (1 + ef**-n) * (1 - eg**-n))
        for j, lag in enumerate(lags):
            common = prefactor * (eg**-lag + eg ** -(n - lag))
            fwd, rev = ef**-lag, ef ** -(n - lag)
            for s, sigma in enumerate((1, -1)):
                rows[s][j][0] += (
                    common
                    * electric
                    * ((1 - sigma * spin) * fwd + (1 + sigma * spin) * rev)
                )
                rows[s][j][1] += (
                    common
                    * magnetic
                    * ((1 + sigma * spin) * fwd + (1 - sigma * spin) * rev)
                )
    assert count == n**3
    return certify(rows)


def tail(minimum, maximum, cube, source):
    interval = source["Interval"]
    bound = source["interval_bounds"]
    clamp = source["intersect"]
    expminus = source["exponential_negative"]
    thermal = source["thermal"]
    assert minimum >= 96 and 2 * cube < minimum
    q = bound(0 if maximum is None else F(1, maximum), F(1, minimum))
    q2 = q * q
    coordinates = []
    cosines = []
    for k in range(cube + 1):
        x = thermal.PI * k
        left = thermal.sine_first_quadrant(x / minimum) * minimum if k else interval(0)
        right = (
            thermal.sine_first_quadrant(x / maximum) * maximum if k and maximum else x
        )
        coordinates.append((interval(left.lo, right.hi, True)) ** 2)
        cosines.append(1 - q2 * coordinates[-1])
    back = bound(0, F(1, 2 ** (minimum // 3)))
    vac = bound(1, 1 + F(1, 2**minimum))
    rows = [[[interval(0), interval(0)] for _ in range(2)] for _ in range(2)]
    for clock_index, shift in enumerate((-1, 3)):
        zero = (6 * F(2) ** (-shift) / vac, 6 * F(2) ** shift * back / vac)
        for s in (0, 1):
            rows[s][clock_index] = [2 * zero[s] / 3, zero[1 - s] / 3]
    for modes in combinations_with_replacement(range(cube + 1), 3):
        if modes == (0, 0, 0):
            continue
        mult = (
            6
            * 2 ** sum(k != 0 for k in modes)
            // prod(factorial(k) for k in Counter(modes).values())
        )
        y = [coordinates[k] for k in modes]
        total = sum(y)
        cross = sum(y[i] * y[j] for i, j in combinations(range(3), 2))
        a = F(1, 2) + 2 * q2 * total
        eps = q2 * (total + 8 * q2 * cross) / (1 + 4 * q2 * total)
        cf = F(5, 4) + eps
        sf = (cf * cf - 1).sqrt()
        ef = cf + sf
        spin = clamp((F(-3, 4) + 2 * q2 * total - eps) / sf, -1, 1)
        root = (total * (1 + q2 * total)).sqrt()
        eg = 1 + 2 * q2 * total + 2 * q * root
        mc = q * (total + 8 * q2 * cross) / (3 * (1 + 4 * q2 * total))
        mc = interval((mc / sf).lo, (mc / F(3, 4)).hi, True)
        pc = 2 * total.sqrt() / 3
        pc = interval((pc / (1 + q2 * total).sqrt()).lo, pc.hi, True)
        fw, fr = expminus(mc), back * expminus(2 * mc)
        gw, gr = expminus(pc), expminus(2 * pc)
        common = mult / (8 * a * root * vac * (1 - expminus(3 * pc)))
        c = [clamp(cosines[k], 0, 1) for k in modes]
        elec = (
            4
            * (1 + q2 * total)
            * sum(c[i] * sum(y[j] for j in range(3) if i != j) for i in range(3))
        )
        mag = 4 * sum(c[i] * c[j] * (y[i] + y[j]) for i, j in combinations(range(3), 2))
        for clock_index, shift in enumerate((-1, 3)):
            photon = gw * eg**-shift + gr * eg**shift
            fwd, rev = fw * ef**-shift, fr * ef**shift
            for s, sigma in enumerate((1, -1)):
                rows[s][clock_index][0] += (
                    common
                    * photon
                    * elec
                    * ((1 - sigma * spin) * fwd + (1 + sigma * spin) * rev)
                )
                rows[s][clock_index][1] += (
                    common
                    * photon
                    * mag
                    * ((1 + sigma * spin) * fwd + (1 - sigma * spin) * rev)
                )
    omitted = source["tail_bound"](cube)
    for early, late in rows:
        for ch in (0, 1):
            early[ch] += bound(0, 28 * omitted)
            late[ch] += bound(0, omitted / 8)
    return certify(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-dir", type=Path, required=True)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--period", type=int)
    group.add_argument(
        "--cell",
        nargs=2,
        type=int,
        help="zero upper endpoint includes arbitrarily large periods",
    )
    parser.add_argument("--cube", type=int, default=28)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions required")
    src = load_inputs(args.source_dir)
    if args.period is not None:
        assert args.period >= 36 and args.period % 3 == 0
        domains = [(args.period, None)]
    elif args.cell is not None:
        domains = [(None, args.cell)]
    else:
        domains = [(n, None) for n in range(36, 96, 3)]
        domains.extend(
            (None, [lo, hi]) for lo, hi in ((96, 128), (128, 192), (192, 384), (384, 0))
        )

    r, s = F(5, 16), F(3, 8)
    assert 2 * r + s == 1
    assert (1 - s) ** 2 * (1 - r) ** 2 * (1 - r * r) / 2 == F(698775, 8388608)
    records = []
    for n, cell in domains:
        ratios = (
            prefix(n, src)
            if n is not None
            else tail(cell[0], cell[1] or None, args.cube, src)
        )
        upper = [
            [-((-v.numerator * 10**6) // v.denominator) for v in row] for row in ratios
        ]
        # A common scale within each spin cancels. A one-third relative error
        # in each diagonal can at most double any within-spin ratio.
        for row in upper:
            for reading, limit in zip(row, (r * r, s * s, (r * s) ** 2), strict=True):
                assert 2 * F(reading, 10**6) < limit
        records.append({"period": n, "cell": cell, "upper_millionths": upper})
    print(
        json.dumps(
            {
                "ordered_compact": True,
                "mass": "-1/2",
                "cube": args.cube,
                "outward_clock_shift": -1,
                "inward_clock_shift": 3,
                "enclosures": records,
            },
            indent=2,
        )
    )
