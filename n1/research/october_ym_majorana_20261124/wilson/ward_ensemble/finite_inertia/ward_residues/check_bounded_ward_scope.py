"""Finite-state detailed balance, exact marked means, and finite Wilson observation."""

from fractions import Fraction as F
import json
import sys
from unittest.mock import patch
import numpy as np
from numpy.testing import assert_allclose
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import bounded_ward
from bounded_ward import observation, reweight
from ward_sample import measure
from wilson_gauge import geometry, initial


def exact_checks():
    masses = range(3)
    states = range(3)
    body = [[2, -5, 7], [3, 1, -2], [-4, 3, 2]]
    wilson = [F(1), F(1, 2), F(1, 4)]
    marks = [
        [
            [1, *[F((i + 3) * (j + 1) - 2 * (k + 1), i + 1) for k in range(18)]]
            for j in masses
        ]
        for i in states
    ]
    rows = [[[body[i][j] * v for v in marks[i][j]] for j in masses] for i in states]
    W = [sum(max(map(abs, block)) for block in row) for row in rows]
    f = [wilson[i] * W[i] for i in states]
    pi = [v / sum(f) for v in f]
    for i in states:
        records = [
            dict(
                sign=int(np.sign(body[i][m])),
                log_abs_pf=10000 + np.log(abs(body[i][m])),
                channels=np.array(marks[i][m][1:], dtype=float).reshape(3, 3, 2),
            )
            for m in masses
        ]
        logw, bounds = reweight(records)
        assert_allclose(logw - 10000, np.log(float(W[i])), atol=3e-12, rtol=0)
        assert_allclose(
            bounds,
            [[float(v / W[i]) for v in block] for block in rows[i]],
            atol=8e-13,
            rtol=0,
        )
        assert_allclose(sum(np.max(abs(bounds), axis=1)), 1, atol=5e-16, rtol=0)
    for m in masses:
        integrals = [sum(wilson[i] * rows[i][m][k] for i in states) for k in range(19)]
        means = [sum(pi[i] * rows[i][m][k] / W[i] for i in states) for k in range(19)]
        assert all(x * sum(f) == v for x, v in zip(means, integrals))
        assert integrals[0] != 0
        assert all(x / means[0] == v / integrals[0] for x, v in zip(means, integrals))
        # Flat storage for one electric probe, chi0,chi1,T0,T1 in entries 1--4.
        delta = sum(
            pi[i]
            * pi[j]
            * (rows[i][m][1] * rows[j][m][4] - rows[i][m][2] * rows[j][m][3])
            / (W[i] * W[j])
            for i in states
            for j in states
        )
        assert (
            delta
            == (integrals[1] * integrals[4] - integrals[2] * integrals[3]) / sum(f) ** 2
        )
    # Wilson-reversible independent Wilson proposal and a separate uniform prior proposal.
    h = F(1, 4)
    prior = F(1, 3)
    kernel = [[F(0) for j in states] for i in states]
    for i in states:
        for j in states:
            increments = (1 - h) * wilson[j] / sum(wilson) * min(
                1, W[j] / W[i]
            ) + h * prior * min(1, f[j] / f[i])
            kernel[i][j] += increments
        kernel[i][i] += 1 - sum(kernel[i])
    c = h * sum(f) * prior / max(f)
    assert all(sum(r) == 1 for r in kernel)
    assert all(
        pi[i] * kernel[i][j] == pi[j] * kernel[j][i] and kernel[i][j] >= c * pi[j]
        for i in states
        for j in states
    )
    return str(c)


def observed_check():
    g = geometry(2)
    rng = np.random.default_rng(924135)
    u = initial(2, rng, True)
    masses = [F(-3, 4) + F(step, 5184) for step in (-1, 0, 1)]
    logw, bounded, action, resid = observation(u, g, masses, (0,))
    rec = [measure(u, g, float(m), (0,)) for m in masses]
    vec = np.array(
        [
            [
                r["sign"] * np.exp(r["log_abs_pf"]) * o
                for o in [1, *np.ravel(r["channels"])]
            ]
            for r in rec
        ]
    )
    env = np.max(abs(vec), axis=1).sum()
    assert_allclose(np.exp(logw) / env, 1, rtol=2e-13)
    assert_allclose(bounded, vec / env, rtol=2e-13, atol=2e-15)
    assert_allclose(action, 96 * rec[0]["plaquette_price"], rtol=2e-15)
    return dict(
        shape=bounded.shape, max_abs=float(np.max(np.abs(bounded))), residual=resid
    )


def branch_check():
    class Draws:
        def __init__(self):
            self.values = iter([0.75, 0.5, 0.25, 0.5, 0.25, 0.5, 0.75, 0.5])

        def random(self):
            return next(self.values)

    from_prior = iter([0, 2, 3])
    from_wilson = iter([1, 4])
    emitted = []

    def start(*args, **kwargs):
        return np.array([next(from_prior)])

    def sweep(field, *args, **kwargs):
        field[0] = next(from_wilson)

    def observation(field, *args):
        site = int(field[0])
        logw, price = [(0, 0), (1, 100), (2, 102), (-1, 0), (-10, 0)][site]
        return logw, np.full((3, 19), site / 10), price, site / 1000

    argv = [
        "bounded_ward.py",
        "--center=-3/4",
        "--seed=2",
        "--warmup=0",
        "--steps=4",
        "--haar-probability=0.5",
        "--beta=8",
    ]
    with (
        patch.object(sys, "argv", argv),
        patch.object(bounded_ward.np.random, "default_rng", return_value=Draws()),
        patch.multiple(
            bounded_ward,
            initial=start,
            sweep=sweep,
            observation=observation,
            emit=emitted.append,
        ),
    ):
        bounded_ward.main()
    assert [r["proposal"] for r in emitted] == [
        "initial",
        "wilson",
        "haar",
        "haar",
        "wilson",
    ]
    assert [r["accepted"] for r in emitted] == [True, True, False, True, False]
    assert [r["signed_weight"][0] for r in emitted] == [0, 0.1, 0.1, 0.3, 0.3]
    assert [r["trial_residual"] for r in emitted] == [0, 0.001, 0.002, 0.003, 0.004]
    return [r["accepted"] for r in emitted[1:]]


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                finite_state_minorization=exact_checks(),
                physical_two_site=observed_check(),
                scripted_proposals=branch_check(),
            )
        )
    )
