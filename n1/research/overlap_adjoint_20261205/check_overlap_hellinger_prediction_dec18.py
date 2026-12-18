#!/usr/bin/env python3
"""Checks the exact Hellinger fluctuation--prediction decomposition."""

import math

import numpy as np


rng = np.random.default_rng(2026121804)
endpoint_strength = 0.29
eta = 0.35
c_eta = math.cos(math.acos(0.25) - eta)


def conditional_means(vectors, weights, labels):
    result = np.zeros_like(vectors)
    for label in np.unique(labels):
        mask = labels == label
        group_weight = float(np.sum(weights[mask]))
        mean = np.sum(weights[mask, None] * vectors[mask], axis=0) / group_weight
        result[mask] = mean
    return result


def weighted_square(values, weights):
    return float(np.sum(weights * np.sum(values**2, axis=1)))


cases = 0
largest_discarded_mean = 0.0
smallest_positive_delta = 1.0
for dimension in range(2, 15):
    for _ in range(80):
        sample_count = 48
        raw_weights = rng.uniform(0.1, 2.0, sample_count)
        weights = raw_weights / np.sum(raw_weights)

        # G1 refines G0: four fine groups grouped into two coarse groups.
        fine_labels = np.arange(sample_count) % 4
        rng.shuffle(fine_labels)
        coarse_labels = fine_labels // 2

        # One safe-flat physical predictor list per coarse group.  Its mark
        # is at most 1/16; exact zero sectors are allowed.
        predictor_lists = np.zeros((2, dimension))
        for coarse in (0, 1):
            tail = rng.random(dimension - 1)
            tail[rng.random(dimension - 1) < 0.35] = 0.0
            if np.sum(tail) == 0.0:
                tail[0] = 1.0
            weighted_degree = float(
                np.dot(np.arange(1, dimension), tail)
            )
            scale = rng.uniform(0.0, 1.0 / 16.0) / weighted_degree
            predictor_lists[coarse, 1:] = scale * tail
            predictor_lists[coarse, 0] = 1.0 - np.sum(
                predictor_lists[coarse, 1:]
            )
            assert np.dot(
                np.arange(dimension), predictor_lists[coarse]
            ) <= 1.0 / 16.0 + 1.0e-15

        predictors = predictor_lists[coarse_labels]

        # Actual complete count lists fluctuate around the physical predictor.
        actual_lists = np.zeros_like(predictors)
        for sample in range(sample_count):
            random_list = rng.dirichlet(np.ones(dimension))
            mixing = rng.uniform(0.0, 0.02)
            actual_lists[sample] = (
                (1.0 - mixing) * predictors[sample]
                + mixing * random_list
            )
        vectors = np.sqrt(actual_lists)
        predictor_vectors = np.sqrt(predictors)

        coarse_means = conditional_means(vectors, weights, coarse_labels)
        fine_means = conditional_means(vectors, weights, fine_labels)

        direct = weighted_square(vectors - predictor_vectors, weights)
        variance_coarse = weighted_square(vectors - coarse_means, weights)
        prediction_coarse = weighted_square(
            coarse_means - predictor_vectors, weights
        )
        variance_fine = weighted_square(vectors - fine_means, weights)
        prediction_fine = weighted_square(
            fine_means - predictor_vectors, weights
        )
        discarded = weighted_square(fine_means - coarse_means, weights)

        assert abs(direct - variance_coarse - prediction_coarse) < 2.0e-13
        assert abs(direct - variance_fine - prediction_fine) < 2.0e-13
        assert abs(variance_coarse - variance_fine - discarded) < 2.0e-13
        assert abs(prediction_fine - prediction_coarse - discarded) < 2.0e-13
        largest_discarded_mean = max(largest_discarded_mean, discarded)

        # Direct conditional two-history evaluation of equation (6).
        pairwise = 0.0
        for label in np.unique(coarse_labels):
            mask = coarse_labels == label
            indices = np.flatnonzero(mask)
            group_weight = float(np.sum(weights[mask]))
            conditional_weights = weights[mask] / group_weight
            for left_position, left in enumerate(indices):
                for right_position, right in enumerate(indices):
                    distance = float(np.sum((vectors[left] - vectors[right]) ** 2))
                    pairwise += (
                        group_weight
                        * conditional_weights[left_position]
                        * conditional_weights[right_position]
                        * distance
                    )
        assert abs(variance_coarse - pairwise / 2.0) < 2.0e-13

        # Complete coefficient realization and #631 terminal constants.
        endpoint_densities = raw_weights
        powers = endpoint_strength ** np.arange(dimension)
        coefficients = endpoint_densities[:, None] * actual_lists / powers
        endpoint_partition = float(np.sum(endpoint_densities))
        vacuum_partition = float(np.sum(coefficients[:, 0]))
        strength_one_partition = float(np.sum(coefficients))
        delta = 1.0 - direct / (2.0 * (1.0 - c_eta))
        if delta > 0.0:
            smallest_positive_delta = min(smallest_positive_delta, delta)
            assert vacuum_partition / endpoint_partition + 2.0e-14 >= (
                delta * math.sin(eta) ** 2
            )
            epsilon = endpoint_strength ** (dimension - 1) * delta * math.sin(eta) ** 2
            assert vacuum_partition / strength_one_partition + 2.0e-14 >= epsilon
        cases += 1


assert largest_discarded_mean > 0.0


# A deterministic fixture with a visibly nonzero discarded conditional mean.
fixture_lists = np.array(
    [
        [0.94, 0.06, 0.00],
        [0.90, 0.08, 0.02],
        [0.84, 0.10, 0.06],
        [0.78, 0.12, 0.10],
    ]
)
fixture_vectors = np.sqrt(fixture_lists)
fixture_weights = np.array([0.1, 0.2, 0.3, 0.4])
fixture_coarse = np.array([0, 0, 0, 0])
fixture_fine = np.array([0, 0, 1, 1])
fixture_r0 = conditional_means(fixture_vectors, fixture_weights, fixture_coarse)
fixture_r1 = conditional_means(fixture_vectors, fixture_weights, fixture_fine)
fixture_discarded = weighted_square(fixture_r1 - fixture_r0, fixture_weights)
assert fixture_discarded > 1.0e-4


print("PASS exact Hellinger prediction budget")
print(f"nested-conditioning cases={cases}")
print(f"largest random discarded-mean variance={largest_discarded_mean:.12e}")
print(f"deterministic discarded-mean variance={fixture_discarded:.12e}")
print(f"smallest positive terminal delta={smallest_positive_delta:.12f}")
