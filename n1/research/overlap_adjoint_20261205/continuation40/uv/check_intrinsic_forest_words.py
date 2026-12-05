#!/usr/bin/env python3
"""Exact free-group controls for the factor-three intrinsic hard fiber.

This checks word equalities, not numerical plaquette samples. Analytic
Lipschitz, Hessian and cluster estimates are separate reviewed arguments.
All words retain order; no commutative or trace reduction is used.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path


def reduced(word):
    out = []
    for edge, sign in word:
        if out and out[-1] == (edge, -sign):
            out.pop()
        else:
            out.append((edge, sign))
    return out


def inverse(word):
    return [(edge, -sign) for edge, sign in reversed(word)]


def walk(sequence, root=(0, 0, 0, 0), period=None):
    at = list(root)
    word = []
    for direction in sequence:
        where = tuple(at) if period is None else tuple(
            at[i] % period[i] for i in range(4)
        )
        word.append(((where, direction), 1))
        at[direction] += 1
    return word


def tree_path(residue):
    return [direction for direction in range(4)
            for _ in range(residue[direction])]


def filling(residue, direction, period=None):
    original = tree_path(residue) + [direction]
    sequence = original[:]
    factors = []

    def swap(position):
        # P_{nu,mu} based after this exact current prefix.
        prefix = walk(sequence[:position], period=period)
        at = [0, 0, 0, 0]
        for axis in sequence[:position]:
            at[axis] += 1
        pair = sequence[position:position + 2]
        assert len(pair) == 2 and pair[0] != pair[1]
        before = walk(pair, tuple(at), period)
        after = walk(pair[::-1], tuple(at), period)
        plaquette = before + inverse(after)
        factors.append(prefix + plaquette + inverse(prefix))
        sequence[position:position + 2] = pair[::-1]

    position = len(sequence) - 1
    while position and sequence[position - 1] > direction:
        swap(position - 1)
        position -= 1

    if residue[direction] == 2:
        # Move the complete three-hop coarse edge past the lower prefix.
        lower = sum(residue[:direction])
        while lower:
            for offset in range(3):
                swap(lower - 1 + offset)
            lower -= 1
        target = [direction] * 3 + [axis for axis in range(4)
                  if axis != direction for _ in range(residue[axis])]
    else:
        terminal = list(residue)
        terminal[direction] += 1
        target = tree_path(terminal)

    assert sequence == target
    expanded = [letter for factor in factors for letter in factor]
    expanded.extend(walk(target, period=period))
    assert reduced(expanded) == reduced(walk(original, period=period))
    return len(factors)


def reference_edge(site, direction, coarse_period):
    if site[direction] % 3 != 2:
        return []
    coarse = tuple((site[i] // 3) % coarse_period[i] for i in range(4))
    return [((coarse, direction), 1)]


def moved(site, direction, period):
    out = list(site)
    out[direction] = (out[direction] + 1) % period[direction]
    return tuple(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    word_checks = 0
    reference_checks = 0
    hard_product_checks = 0
    observed_internal = 0
    observed_crossing = 0

    for period in (None, (3, 3, 3, 3), (6, 6, 6, 6), (6, 3, 6, 3)):
        for residue in itertools.product(range(3), repeat=4):
            for direction in range(4):
                count = filling(residue, direction, period)
                if residue[direction] == 2:
                    exact = sum(residue[direction + 1:]) + 3 * sum(residue[:direction])
                    assert count == exact <= 18
                    observed_crossing = max(observed_crossing, count)
                else:
                    exact = sum(residue[direction + 1:])
                    assert count == exact <= 6
                    observed_internal = max(observed_internal, count)
                word_checks += 1

    # Arbitrary coarse symbols are noncommuting free generators, including
    # distinct periodic holonomies. Every fine face is checked exactly.
    for coarse_period in ((1, 1, 1, 1), (2, 2, 2, 2), (2, 1, 2, 1)):
        period = tuple(3 * length for length in coarse_period)
        for site in itertools.product(*(range(n) for n in period)):
            for mu, nu in itertools.combinations(range(4), 2):
                after_mu = moved(site, mu, period)
                after_nu = moved(site, nu, period)
                word = reference_edge(site, mu, coarse_period)
                word += reference_edge(after_mu, nu, coarse_period)
                word += inverse(reference_edge(after_nu, mu, coarse_period))
                word += inverse(reference_edge(site, nu, coarse_period))
                if site[mu] % 3 == site[nu] % 3 == 2:
                    coarse = tuple(site[i] // 3 for i in range(4))
                    coarse_mu = moved(coarse, mu, coarse_period)
                    coarse_nu = moved(coarse, nu, coarse_period)
                    expected = [((coarse, mu), 1), ((coarse_mu, nu), 1),
                                ((coarse_nu, mu), -1), ((coarse, nu), -1)]
                else:
                    expected = []
                assert reduced(word) == reduced(expected)
                reference_checks += 1
        for coarse in itertools.product(*(range(n) for n in coarse_period)):
            root = tuple(3 * i for i in coarse)
            for direction in range(4):
                at = root
                word = []
                for _ in range(3):
                    word += reference_edge(at, direction, coarse_period)
                    at = moved(at, direction, period)
                assert reduced(word) == [((coarse, direction), 1)]
                hard_product_checks += 1

    assert (observed_internal, observed_crossing) == (6, 18)
    here = Path(__file__).resolve().parent
    files = (Path(__file__).resolve(), here / "intrinsic_hard_fiber_geometry.md")
    receipt = {
        "kind": "exact finite noncommuting word controls; not an analytic proof",
        "result": "pass",
        "word_equalities": word_checks,
        "fine_reference_plaquette_equalities": reference_checks,
        "hard_coarse_product_equalities": hard_product_checks,
        "maximum_internal_fill": observed_internal,
        "maximum_crossing_fill": observed_crossing,
        "arithmetic": "integer lattice coordinates and ordered free-group cancellation",
        "retained": "all 324 residual-coordinate/direction types; universal cover and periodic repetitions",
        "sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
    }
    text = json.dumps(receipt, indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
