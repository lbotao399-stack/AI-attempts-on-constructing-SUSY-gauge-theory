#!/usr/bin/env python3
"""Finite exact checks for the terminal two-list mark criterion."""

from fractions import Fraction
from math import sqrt
from random import Random


def main() -> None:
    rng = Random(305730)
    checks = 0

    # Random nonnegative multiaffine coefficient laws, including vacuum zeros.
    for _ in range(5000):
        labels = rng.randint(2, 8)
        atoms = rng.randint(2, 8)
        strength = Fraction(rng.randint(1, 9), rng.randint(10, 30))
        gauge_weight = [Fraction(rng.randint(1, 20), 1) for _ in range(atoms)]
        coefficients = []
        for atom in range(atoms):
            row = []
            vacuum_zero = rng.choice((False, False, True))
            base = Fraction(0) if vacuum_zero else Fraction(rng.randint(1, 20), 1)
            for mask in range(1 << labels):
                if mask == 0:
                    value = base
                elif mask & (mask - 1) == 0:
                    value = base  # exact single-pair chiral identity
                else:
                    value = Fraction(rng.randint(0, 30), 1)
                row.append(value)
            coefficients.append(row)

        z0 = sum(gauge_weight[u] * coefficients[u][0] for u in range(atoms))
        if z0 == 0:
            continue
        zt = Fraction(0)
        mark_numerator = Fraction(0)
        empty_numerator = z0
        q = [[Fraction(0) for _ in range(labels)] for _ in range(atoms)]
        top_atom_mass = [Fraction(0) for _ in range(atoms)]
        for u in range(atoms):
            local = Fraction(0)
            marked = [Fraction(0) for _ in range(labels)]
            for mask, coefficient in enumerate(coefficients[u]):
                power = mask.bit_count()
                term = coefficient * strength**power
                local += term
                mark_numerator += gauge_weight[u] * power * term
                for i in range(labels):
                    if mask & (1 << i):
                        marked[i] += term
            zt += gauge_weight[u] * local
            top_atom_mass[u] = gauge_weight[u] * local
            if local:
                q[u] = [item / local for item in marked]

        mean_mark = mark_numerator / zt
        empty_probability = empty_numerator / zt
        assert empty_probability == z0 / zt
        assert empty_probability >= 1 - mean_mark
        if mean_mark < 1:
            epsilon = 1 - mean_mark
            block = rng.choice((3, 4, 9, 28))
            contact = Fraction(block - 1, 2 * block)
            top_ratio = contact**labels * zt / z0
            assert top_ratio <= 1 / epsilon
            checks += 1
        checks += 2

        # Weighted two-list inequality, with arbitrary positive weights.
        weights = [Fraction(rng.randint(1, 20), 50 * labels) for _ in range(labels)]
        weight_sum = sum(weights)
        collision = Fraction(0)
        marginal = [Fraction(0) for _ in range(labels)]
        for u in range(atoms):
            probability = top_atom_mass[u] / zt
            for i in range(labels):
                marginal[i] += probability * q[u][i]
                collision += probability * q[u][i] ** 2 / weights[i]
        assert mean_mark == sum(marginal)
        assert mean_mark**2 <= weight_sum * collision
        checks += 2

        # Exact three-level decomposition on nested partitions
        # F=sigma(u mod 2) subset G=sigma(u mod 4) subset sigma(U).
        coarse = [u % 2 for u in range(atoms)]
        middle = [u % 4 for u in range(atoms)]
        fine_variance = Fraction(0)
        discarded = Fraction(0)
        predictor = Fraction(0)
        coarse_means = []
        for i in range(labels):
            coarse_mass = [Fraction(0), Fraction(0)]
            coarse_sum = [Fraction(0), Fraction(0)]
            middle_mass = [Fraction(0) for _ in range(4)]
            middle_sum = [Fraction(0) for _ in range(4)]
            for u in range(atoms):
                probability = top_atom_mass[u] / zt
                coarse_mass[coarse[u]] += probability
                coarse_sum[coarse[u]] += probability * q[u][i]
                middle_mass[middle[u]] += probability
                middle_sum[middle[u]] += probability * q[u][i]
            coarse_mean = [
                coarse_sum[j] / coarse_mass[j] if coarse_mass[j] else Fraction(0)
                for j in range(2)
            ]
            coarse_means.append(coarse_mean)
            middle_mean = [
                middle_sum[j] / middle_mass[j] if middle_mass[j] else Fraction(0)
                for j in range(4)
            ]
            for u in range(atoms):
                probability = top_atom_mass[u] / zt
                fine_variance += probability * (q[u][i] - middle_mean[middle[u]])**2 / weights[i]
                discarded += probability * (middle_mean[middle[u]] - coarse_mean[coarse[u]])**2 / weights[i]
                predictor += probability * coarse_mean[coarse[u]]**2 / weights[i]
        assert collision == fine_variance + discarded + predictor
        checks += 1

        # Minkowski comparison of the coarse predictor with an F-measurable h.
        reference = [[Fraction(rng.randint(0, 10), 10) for _ in range(2)]
                     for _ in range(labels)]
        reference_norm = Fraction(0)
        bias_norm = Fraction(0)
        for i in range(labels):
            for u in range(atoms):
                probability = top_atom_mass[u] / zt
                h = reference[i][coarse[u]]
                reference_norm += probability * h * h / weights[i]
                bias_norm += probability * (coarse_means[i][coarse[u]] - h) ** 2 / weights[i]
        assert sqrt(float(predictor)) <= (sqrt(float(reference_norm))
                                            + sqrt(float(bias_norm)) + 2e-12)
        checks += 1

    # Explicit vacuum-null law: empty and singleton coefficients vanish.
    # With two labels only the double mark survives, so both labels are forced.
    weights = [Fraction(1, 10), Fraction(1, 10)]
    q_forced = [Fraction(1), Fraction(1)]
    collision_forced = sum(q_forced[i] ** 2 / weights[i] for i in range(2))
    assert collision_forced == 20
    checks += 1

    # Exact physical contact and source-strength invoice.
    for block in range(3, 200):
        contact = Fraction(block - 1, 2 * block)
        strength = Fraction(1, 1) / (block * contact)
        assert strength == Fraction(2, block - 1)
        assert block * contact * strength == 1
        assert 0 < contact < 1
        checks += 4

    print(f"PASS {checks} checks")


if __name__ == "__main__":
    main()
