"""Check Pfaffian/cofactor coprimality on a six-to-the-fourth thermal one-link circle."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import numpy as np
from sympy import Poly, symbols
from modular_ward import WilsonField


def fixed_links(w, mu):
    # The unlisted fundamental links are identity. The supplied integer triples
    # are ordinary stereographic coordinates for the rational unit quaternions.
    n = w.n

    def ix(t, x=0, y=0, z=0):
        return int(np.ravel_multi_index((t, x, y, z), (n,) * 4))

    data = [
        (ix(0), (mu + 1) % 4, [1, 2, 1]),
        (ix(0, 1), 3, [2, -1, 3]),
        (ix(1), 1, [2, 1, -1]),
        (ix(2), 2, [-1, 2, 2]),
        (ix(3), 3, [3, -2, 1]),
        (ix(1, 0, 1), 0, [1, 1, -3]),
        (ix(2, 1), 0, [-2, 2, 1]),
        (ix(3, 0, 0, 1), 2, [1, 3, -2]),
    ]
    return {(x, k): w.chart(t) for x, k, t in data}


def as_poly(coeffs, var, p):
    return Poly.from_list([int(a) for a in reversed(coeffs)], gens=var, modulus=p)


def polynomials(mass, direction, prime, global_check=True):
    p = prime
    w = WilsonField(p, 6, (mass.numerator * pow(mass.denominator, -1, p)) % p)
    var = symbols("y")
    unit = next(k for k in range(2, p) if pow(k, 32, p) == 1 and pow(k, 16, p) != 1)
    static = fixed_links(w, direction)
    origins = (0, 21, 111, 126)
    for shift in range(1, 16):
        ys = [shift * pow(unit, j, p) % p for j in range(32)]
        dets = []
        channels = []
        for j, y in enumerate(ys):
            inv = w.inv(y)
            q = np.array(
                [(y + inv) * w.inv2 % p, 0, 0, (y - inv) * w.inv(2 * w.I) % p],
                dtype=np.int64,
            )
            det, c = w.measure(
                static | {(0, direction): q}, origins, check=global_check and j == 0
            )
            if det == 0:
                break
            dets.append(det)
            channels.append(c)
        if len(dets) == 32:
            break
    else:
        raise ValueError("No invertible 32-phase grid")
    dets = np.array(dets, dtype=np.int64)
    channels = np.array(channels, dtype=np.int64).reshape(32, -1)

    def interpolate(values, power):
        ypow = np.array([pow(y, power, p) for y in ys])
        values = (values.T * ypow).T % p
        transform = np.array(
            [
                [pow(unit, -k * j, p) * pow(shift, -k, p) % p for j in range(32)]
                for k in range(32)
            ],
            dtype=np.int64,
        )
        return (transform @ values % p) * w.inv(32) % p

    ds = interpolate(dets, 8)
    assert not np.any(ds[17:])
    detpoly = as_poly(ds[:17], var, p)
    scalar, parts = detpoly.sqf_list()
    square = Poly(1, var, modulus=p)
    for factor, e in parts:
        if e % 2:
            raise ValueError("Determinant is not a Laurent square")
        square *= factor ** (e // 2)
    assert square**2 * scalar == detpoly
    vals = interpolate(dets[:, None] * channels % p, 10)
    assert not np.any(vals[21:])
    assert square.degree() == 8 and square.nth(0) != 0
    cofactors = []
    for col in vals.T:
        num = as_poly(col[:21], var, p)
        co, r = num.div(square)
        assert r.is_zero and co.degree() <= 12
        cofactors.append(co)
    return square, cofactors, shift, unit


def check(mass, direction, prime, global_check=True):
    p = prime
    square, cofactors, shift, unit = polynomials(mass, direction, prime, global_check)
    gcds = [int(square.gcd(co).degree()) for co in cofactors]
    res = [int(square.resultant(co)) % p for co in cofactors]
    assert len(res) == 18 and all(res) and gcds == [0] * 18
    return dict(
        prime=p,
        mass=str(mass),
        direction=direction,
        grid_shift=shift,
        grid_root=unit,
        global_residual_checked=global_check,
        pf_polynomial_low_to_high=[int(square.nth(i)) % p for i in range(9)],
        degree=int(square.degree()),
        constant=int(square.nth(0)) % p,
        gcd_degrees=np.array(gcds).reshape(3, 3, 2).tolist(),
        resultants=np.array(res).reshape(3, 3, 2).tolist(),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mass", choices=("-3/4", "-7/8"))
    parser.add_argument("--direction", type=int, choices=range(4))
    args = parser.parse_args()
    reference = json.loads(Path(__file__).with_name("resultants.json").read_text())
    masses = ("-3/4", "-7/8")
    assert len(reference) == 8 and {
        (row["mass"], row["direction"]) for row in reference
    } == {(m, d) for m in masses for d in range(4)}
    for row in reference:
        if args.mass is not None and row["mass"] != args.mass:
            continue
        if args.direction is not None and row["direction"] != args.direction:
            continue
        actual = check(Fraction(row["mass"]), row["direction"], 12289)
        assert actual == row, (row["mass"], row["direction"])
        print(row["mass"], row["direction"], "18 verified resultants", flush=True)
