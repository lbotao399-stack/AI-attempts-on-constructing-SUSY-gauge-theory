#!/usr/bin/env python3
"""Finite checks for the bounded scalar terminal-mark variance gate."""

import math

import numpy as np


def terminal_from_y(y: np.ndarray) -> np.ndarray:
    return np.linalg.inv(np.eye(y.shape[0]) + 1.0j * y)


def mark(terminal: np.ndarray) -> float:
    return float(
        np.trace(
            np.eye(terminal.shape[0])
            - (terminal + terminal.conj().T) / 2.0
        ).real
        / 4.0
    )


def terminal_with_kernel(y: np.ndarray, kernel_dimension: int) -> np.ndarray:
    answer = np.zeros_like(y)
    finite_dimension = y.shape[0] - kernel_dimension
    if finite_dimension:
        finite_y = y[kernel_dimension:, kernel_dimension:]
        answer[kernel_dimension:, kernel_dimension:] = terminal_from_y(finite_y)
    return answer


def check_mark_and_kernel_blocks() -> None:
    rng = np.random.default_rng(613)
    for kernel_dimension in (0, 4, 8):
        for _ in range(30):
            raw = rng.normal(size=(12, 12)) + 1.0j * rng.normal(
                size=(12, 12)
            )
            y = (raw + raw.conj().T) / 10.0
            terminal = terminal_with_kernel(y, kernel_dimension)
            assert np.linalg.norm(
                (terminal + terminal.conj().T) / 2.0
                - terminal @ terminal.conj().T
            ) < 2.0e-12
            value = mark(terminal)
            assert kernel_dimension / 4.0 <= value <= 3.0 + 1.0e-12


def check_scalar_variance_gate() -> None:
    rng = np.random.default_rng(305)
    for _ in range(100):
        groups = 5
        per_group = 9
        actual_marks = []
        flat_marks = []
        group_keys = []
        cutoffs = []

        for group in range(groups):
            raw_flat = rng.normal(size=(8, 8)) + 1.0j * rng.normal(
                size=(8, 8)
            )
            y_flat = (raw_flat + raw_flat.conj().T) / 30.0
            flat_terminal = terminal_from_y(y_flat)
            while mark(flat_terminal) > 1.0 / 16.0:
                y_flat *= 0.5
                flat_terminal = terminal_from_y(y_flat)
            flat_value = mark(flat_terminal)
            assert flat_value <= 1.0 / 16.0
            cutoff = (group + 1.0) / groups

            for sample in range(per_group):
                raw = rng.normal(size=(8, 8)) + 1.0j * rng.normal(
                    size=(8, 8)
                )
                y = y_flat + (raw + raw.conj().T) / 15.0
                terminal = terminal_from_y(y)
                if sample == 0 and group % 2 == 0:
                    terminal = terminal_with_kernel(y, 4)
                actual_value = mark(terminal)
                trace_discrepancy = np.trace(
                    (
                        flat_terminal
                        + flat_terminal.conj().T
                        - terminal
                        - terminal.conj().T
                    )
                    / 2.0
                ).real / 4.0
                assert abs(actual_value - flat_value - trace_discrepancy) < 2.0e-12
                actual_marks.append(actual_value)
                flat_marks.append(flat_value)
                group_keys.append(group)
                cutoffs.append(cutoff)

        actual_marks = np.asarray(actual_marks)
        flat_marks = np.asarray(flat_marks)
        cutoffs = np.asarray(cutoffs)
        discrepancy = actual_marks - flat_marks
        conditional_mean = np.zeros_like(discrepancy)
        for group in range(groups):
            indices = np.asarray(group_keys) == group
            conditional_mean[indices] = discrepancy[indices].mean()

        variance = np.mean(
            cutoffs * (discrepancy - conditional_mean) ** 2
        )
        discarded_mean = np.mean(cutoffs * conditional_mean**2)
        second_moment = np.mean(cutoffs * discrepancy**2)
        assert abs(second_moment - variance - discarded_mean) < 2.0e-13

        outside_mark = np.mean((1.0 - cutoffs) * actual_marks)
        full_mean = actual_marks.mean()
        bound = outside_mark + 1.0 / 16.0 + math.sqrt(
            variance + discarded_mean
        )
        prediction_bound = outside_mark + 1.0 / 16.0 + math.sqrt(
            variance
        ) + np.mean(cutoffs * np.maximum(conditional_mean, 0.0))
        assert full_mean <= bound + 1.0e-12
        assert full_mean <= prediction_bound + 1.0e-12


def check_constants() -> None:
    h = math.pi / 3.0
    a_h = 2.0 * h / (
        math.pi * math.sqrt(2.0 * math.sqrt(5.0) * (math.sqrt(5.0) + 1.0))
    )
    coefficient = 9.0 * a_h / (4096.0 * math.sqrt(3.0))
    assert 2.22e-4 < coefficient < 2.23e-4


def check_full_strength_event_bookkeeping() -> None:
    rng = np.random.default_rng(598)
    for _ in range(100):
        products = rng.random(200)
        mean_product = float(products.mean())
        threshold = mean_product / 2.0
        probability = float(np.mean(products >= threshold))
        assert probability + 1.0e-15 >= mean_product / (2.0 - mean_product)

        factors = rng.random(12)
        product = float(np.prod(factors))
        assert float(np.min(factors)) + 1.0e-15 >= product


if __name__ == "__main__":
    check_mark_and_kernel_blocks()
    check_scalar_variance_gate()
    check_constants()
    check_full_strength_event_bookkeeping()
    print(
        "PASS: bounded marks, kernels, scalar variance, discarded means, "
        "and full-strength event bookkeeping"
    )
