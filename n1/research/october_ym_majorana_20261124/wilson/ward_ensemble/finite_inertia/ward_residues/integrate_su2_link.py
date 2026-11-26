"""Integrate the signed bare Pfaffian and 18 physical marks over one full SU(2) link."""

from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np
from scipy.special import ive

from certify_full_link import archived_field
from one_link_ward import WilsonLinkCircle
from wilson_gauge import geometry, mul, staple


def sphere_rule():
    points = []
    for count, weight in ((1, 1 / 21), (2, 4 / 105), (3, 9 / 280)):
        for coordinates in combinations(range(3), count):
            for signs in product((-1, 1), repeat=count):
                point = np.zeros(3)
                point[list(coordinates)] = np.array(signs) / np.sqrt(count)
                points.append((weight, point))
    return points


def integrated_marks(circle, pole, strength, radial_count, frame, anchor):
    degree = 6
    harmonics = np.arange(1, degree + 2)
    angles = np.arange(1, radial_count + 1) * np.pi / (radial_count + 1)
    characters = np.sin(angles[:, None] * harmonics) / np.sin(angles[:, None])
    radial_weights = 2 * np.sin(angles) ** 2 / (radial_count + 1)
    values = []
    signs = set()
    max_residual = 0
    for theta in angles:
        row = np.zeros(19)
        for weight, direction in sphere_rule():
            q = mul(pole, np.r_[np.cos(theta), np.sin(theta) * (frame @ direction)])
            result = circle.measure(q)
            signs.add(result["sign"])
            max_residual = max(max_residual, result["source_residual"])
            signed = result["sign"] * np.exp(result["log_abs_pf"] - anchor)
            row += weight * signed * np.r_[1, np.asarray(result["channels"]).ravel()]
        values.append(row)
    coefficients = characters.T @ (np.array(values) * radial_weights[:, None])
    if strength == 0:
        moments = np.r_[1, np.zeros(degree)]
    else:
        moments = harmonics * ive(harmonics, strength) / ive(1, strength)
    return moments @ coefficients, signs, max_residual


def verify(directory):
    geo = geometry(6)
    results = []
    axis = np.array([1.0, 2.0, 2.0]) / 3
    frame = 2 * np.outer(axis, axis) - np.eye(3)
    for info in json.loads((directory / "verified-fields.json").read_text()):
        p = archived_field(directory, info["seed"], info["field_sha256"]).astype(float)
        links = p / np.linalg.norm(p, axis=-1, keepdims=True)
        local_staple = staple(links, geo[1], geo[2], np.array([0]), 0)[0]
        strength = 8 * np.linalg.norm(local_staple)
        assert strength > 0
        pole = local_staple * np.array([1, -1, -1, -1]) / np.linalg.norm(local_staple)
        for offset in (-1, 0, 1):
            mass = Fraction(info["mass"]) + Fraction(offset, 5184)
            c = WilsonLinkCircle(links, geo, float(mass), 0, 0, (0, 21, 111, 126))
            base = c.measure(links[0, 0])
            assert base["sign"] == c.base_sign == -1
            for test in (pole, -pole):
                measured = c.measure(test)
                price_change = (
                    -8
                    * 6
                    * len(links)
                    * (measured["plaquette_price"] - base["plaquette_price"])
                )
                assert (
                    abs(price_change - strength * np.dot(test - links[0, 0], pole))
                    < 2e-9
                )
            # The fixed normalization divides every integrand by |P| at the archived link.
            v, s, res = integrated_marks(
                c, pole, strength, 7, np.eye(3), base["log_abs_pf"]
            )
            w, t, err = integrated_marks(
                c, pole, strength, 8, frame, base["log_abs_pf"]
            )
            delta = float(np.max(abs(v - w)))
            assert s == t == {-1} and v[0] < 0 and delta < 1e-8 * max(1, max(abs(v)))
            results.append(
                dict(
                    seed=info["seed"],
                    mass=str(mass),
                    central_mass=info["mass"],
                    field_sha256=info["field_sha256"],
                    wilson_stiffness=8,
                    staple_strength=strength,
                    total_link_evaluations=26 * 15,
                    max_wilson_residual=max(res, err),
                    max_changed_cubature_difference=delta,
                    signed_pf_over_archived_abs_under_pure_link=float(v[0]),
                    signed_marks_over_archived_abs_under_pure_link=v[1:]
                    .reshape(3, 3, 2)
                    .tolist(),
                    channels_under_absolute_link=(v[1:] / v[0])
                    .reshape(3, 3, 2)
                    .tolist(),
                )
            )
    return results


if __name__ == "__main__":
    print(
        json.dumps(
            verify(Path(__file__).resolve().parents[1]), indent=2, allow_nan=False
        )
    )
