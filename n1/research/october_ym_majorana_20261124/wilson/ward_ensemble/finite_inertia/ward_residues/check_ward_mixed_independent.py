"""Test endpoint numerators at the center Pfaffian roots with direct rational fits."""

from fractions import Fraction
import json
from pathlib import Path
import numpy as np
import check_ward_residues_independent as circle


def polynomials(mass, direction):
    p = circle.P
    w = circle.WilsonField(p, 6, mass.numerator * pow(mass.denominator, -1, p) % p)
    fixed = circle.links(direction, w)
    phases = []
    channels = []
    for y in range(27, 100):
        inv = pow(y, -1, p)
        q = np.array(
            [(y + inv) * pow(2, -1, p) % p, 0, 0, (y - inv) * pow(2 * w.I, -1, p) % p]
        )
        measured = circle.direct_measure(w, fixed | {(0, direction): q}, not phases)
        if measured is None:
            continue
        phases.append(y)
        channels.append(measured)
        if len(phases) == 24:
            break
    assert len(phases) == 24
    exponents = np.array([[pow(y, j, p) for j in range(13)] for y in phases])
    values = np.array(channels) * exponents[:, 2:3] % p
    matrix = np.column_stack(
        (exponents[:21], -values[:21, 0:1] * exponents[:21, :8] % p)
    )
    target = values[:21, 0:1] * exponents[:21, 8:9] % p
    fit = circle.solve(matrix, target).ravel()
    denominator = np.r_[fit[13:], 1]
    eval_den = exponents[:, :9] @ denominator % p
    assert denominator[0] and np.all(eval_den) and not np.any(denominator[1::2])
    numerator = circle.solve(exponents[:13], values[:13] * eval_den[:13, None] % p)
    assert np.array_equal(exponents @ numerator % p, values * eval_den[:, None] % p)
    assert circle.gcd(denominator, numerator[:, 0]) == 0
    return denominator, numerator, phases


def pair(prime, base, direction):
    circle.P = prime
    denominator, _, _ = polynomials(base, direction)
    for step in (-1, 1):
        mass = base + Fraction(step, 5184)
        body, marks, phases = polynomials(mass, direction)
        degrees = [circle.gcd(denominator, target) for target in (body, *marks.T)]
        yield dict(
            prime=prime,
            base=str(base),
            endpoint=str(mass),
            direction=direction,
            phases=phases,
            gcd_degrees=degrees,
        )


if __name__ == "__main__":
    receipt = [
        json.loads(row)
        for row in Path(__file__)
        .with_name("ward_mixed_independent.jsonl")
        .read_text()
        .splitlines()
    ]
    assert len(receipt) == 16
    for index, (base, direction) in enumerate(
        (base, direction)
        for base in (Fraction(-3, 4), Fraction(-7, 8))
        for direction in range(4)
    ):
        rows = list(pair(18433, base, direction))
        assert (
            all(r["gcd_degrees"] == [0] * 19 for r in rows)
            and rows == receipt[2 * index : 2 * index + 2]
        )
        print(base, direction, "38 coprime numerators modulo 18433", flush=True)
