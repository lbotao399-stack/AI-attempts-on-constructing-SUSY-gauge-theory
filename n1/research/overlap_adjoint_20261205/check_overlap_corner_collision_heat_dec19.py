#!/usr/bin/env python3
"""Checks for the corner-pressure collision heat window."""

from __future__ import annotations

from fractions import Fraction
from itertools import product
import math


def exponent_checks() -> int:
    checks = 0
    new_pressure = Fraction(-3, 2)
    translated = 1 + new_pressure
    box = Fraction(-1, 8)
    information = -2 + box
    old_information = Fraction(-103, 50)
    assert translated == Fraction(-1, 2)
    assert information == Fraction(-17, 8)
    assert information < old_information
    assert information - old_information == Fraction(-13, 200)
    checks += 4

    for power in range(2, 80):
        beta = Fraction(power**8)
        h = Fraction(power)
        assert h**8 == beta
        assert h**Fraction(7, 1) <= beta
        assert h**11 / beta <= h**3
        checks += 3
    return checks


def incidence_checks() -> int:
    checks = 0
    for n in range(3, 9):
        links = []
        faces = []
        for site in product(range(n), repeat=4):
            for axis in range(4):
                links.append((site, axis))
            for first in range(4):
                for second in range(first + 1, 4):
                    faces.append((site, first, second))

        link_faces = {link: set() for link in links}
        for face_index, (site, first, second) in enumerate(faces):
            shifted_first = list(site)
            shifted_first[first] = (shifted_first[first] + 1) % n
            shifted_second = list(site)
            shifted_second[second] = (shifted_second[second] + 1) % n
            boundary = (
                (site, first),
                (tuple(shifted_first), second),
                (tuple(shifted_second), first),
                (site, second),
            )
            assert len(set(boundary)) == 4
            for link in boundary:
                link_faces[link].add(face_index)
            checks += 1
        assert all(len(indices) == 6 for indices in link_faces.values())
        assert sum(len(indices) for indices in link_faces.values()) == 4 * len(faces)
        checks += 2
    return checks


def heat_time_checks() -> int:
    checks = 0
    for log_beta in (10, 20, 40, 80, 120, 160, 240, 320):
        ell = 1 + log_beta
        log_volume = 1000 + 100 * log_beta
        for delta in (0.25, 0.75, 1.25, 1.75):
            new_time = (
                log_volume
                + 2 * math.log(ell)
                - (17 / 8 - delta) * log_beta
            ) / 24
            old_time = (
                log_volume - (103 / 50 - delta) * log_beta
            ) / 24
            log_first = (
                log_volume + 2 * math.log(ell)
                - Fraction(17, 8) * log_beta - 24 * new_time
            )
            assert abs(float(log_first) + delta * log_beta) < 2.0e-10
            log_second = log_volume - 30 * new_time
            formula_log = (
                -log_volume / 4 - Fraction(5, 2) * math.log(ell)
                + Fraction(5, 4) * (Fraction(17, 8) - delta) * log_beta
            )
            assert abs(float(log_second - formula_log)) < 3.0e-10
            if 2 * math.log(ell) < Fraction(13, 200) * log_beta:
                assert new_time < old_time
            assert new_time > 0
            checks += 4
    return checks


def profile_dominance_checks() -> int:
    checks = 0
    for log_beta in range(100, 2001, 25):
        ell = 1 + log_beta
        log_pressure_over_box = 31 * math.log(ell) - 3 * log_beta / 8
        if log_beta >= 1000:
            assert log_pressure_over_box < 0
        expanded = (
            (33 * math.log(ell) - log_beta / 2)
            - (2 * math.log(ell) - log_beta / 8)
        )
        assert abs(log_pressure_over_box - expanded) < 2.0e-13
        checks += 2
    return checks


def collision_truncation_checks() -> int:
    checks = 0
    for denominator in range(2, 18):
        grid = [Fraction(i, denominator) for i in range(denominator + 1)]
        for values in product(grid, repeat=3):
            mean = sum(values)
            variance = sum(value * value for value in values)
            for short_loss in grid:
                for long_loss in (Fraction(0), Fraction(1, denominator)):
                    if short_loss + long_loss <= variance:
                        middle = variance - short_loss - long_loss
                        reconstructed = middle + short_loss + long_loss
                        assert reconstructed == variance
                        assert Fraction(0) <= variance - middle <= short_loss + long_loss
                        checks += 2
    return checks


def main() -> None:
    counts = {
        "exponents": exponent_checks(),
        "hypercubic_incidence": incidence_checks(),
        "heat_times": heat_time_checks(),
        "profile_dominance": profile_dominance_checks(),
        "collision_truncation": collision_truncation_checks(),
    }
    print("PASS corner-pressure collision heat window")
    print(counts)
    print(f"checks={sum(counts.values())}")
    print("information coefficient: ell^2 beta^(-17/8)")


if __name__ == "__main__":
    main()
