#!/usr/bin/env python3
"""Exact finite replay for the native corner accretivity obstruction.

No floating-point arithmetic, Haar simulation, or analytic uniformity claim.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path


def cyclotomic_reduce(coefficients, b):
    """Remainder modulo Phi_(3^j)(z)=z^(2b/3)+z^(b/3)+1."""
    out = [Fraction(0) for _ in range(b)]
    for k, v in coefficients.items():
        out[k % b] += v
    step = b // 3
    for k in range(b - 1, 2 * step - 1, -1):
        v = out[k]
        out[k] = 0
        out[k - step] -= v
        out[k - 2 * step] -= v
    return tuple(out[:2 * step])


def polynomial_add(*polys):
    out = Counter()
    for poly in polys:
        for k, v in poly.items():
            out[k] += v
    return dict(out)


def polynomial_multiply(left, right):
    out = Counter()
    for i, a in left.items():
        for j, b in right.items():
            out[i + j] += a * b
    return dict(out)


def polynomial_scale(poly, scalar):
    return {k: scalar * v for k, v in poly.items()}


def spatial_r(y, b):
    r = 0
    while not all(v < 3 ** (r + 1) for v in y):
        r += 1
    assert 3 ** r <= b // 3
    return r


def native_path_selected_steps(start, b):
    """Literal source algorithm, including all four axes and every fine edge."""
    x = list(start)
    active = 0
    traversed = 0
    seen = set()
    width = 1
    while width < b:
        for axis in range(4):
            steps = ((start[axis] // width) % 3) * width
            for _ in range(steps):
                edge = (tuple(x), axis)
                assert edge not in seen
                seen.add(edge)
                if axis == 3 and x[:3] == [0, 0, 0]:
                    active += 1
                x[axis] -= 1
                assert 0 <= x[axis] < b
                traversed += 1
        width *= 3
    assert x == [0, 0, 0, 0]
    assert traversed <= 4 * (b - 1)
    return active, traversed


def shift(x, axis, N):
    out = list(x)
    out[axis] = (out[axis] + 1) % N
    return tuple(out)


def fundamental_exponent(x, axis, b, N, thermal=True):
    """U=exp(i*pi*sigma3*exponent/(2b)); exact exponent modulo4b."""
    if axis != 3:
        return 0
    result = 2 if all(v % b == 0 for v in x[:3]) else 0
    if thermal and x[3] == N - 1:
        result += b  # h=i sigma3
    return result


def plaquette_exponent(x, mu, nu, b, N, thermal=True):
    return (
        fundamental_exponent(x, mu, b, N, thermal)
        + fundamental_exponent(shift(x, mu, N), nu, b, N, thermal)
        - fundamental_exponent(shift(x, nu, N), mu, b, N, thermal)
        - fundamental_exponent(x, nu, b, N, thermal)
    ) % (4 * b)


def run(source_root):
    checks = Counter()
    path_counts = {}
    edge_counts = {}
    for b in (3, 9):
        rows = {}
        edges = 0
        for x in itertools.product(range(b), repeat=4):
            actual, traversed = native_path_selected_steps(x, b)
            r = spatial_r(x[:3], b)
            expected = 3 ** r * (x[3] // 3 ** r)
            assert actual == expected
            rows.setdefault(x[:3], Counter())[actual] += 1
            checks['literal_paths'] += 1
            edges += traversed
        for y, poly in rows.items():
            assert not any(cyclotomic_reduce(poly, b))
            assert not any(cyclotomic_reduce({-k: v for k, v in poly.items()}, b))
            checks['full_temporal_mean_pairs'] += 1
        path_counts[str(b)] = b ** 4
        edge_counts[str(b)] = edges

    # Larger exact phase sums use the proved digit formula, not a full path replay.
    for b in (27, 81, 243):
        width = 1
        while width < b:
            poly = Counter(width * (t // width) for t in range(b))
            assert not any(cyclotomic_reduce(poly, b))
            checks['larger_phase_classes'] += 1
            width *= 3

    for b in (3, 9):
        # All six plaquette orientations on one repeating fine cell.
        counts = Counter()
        for x in itertools.product(range(b), repeat=4):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    value = plaquette_exponent(x, mu, nu, b, b, False)
                    assert value in (0, 2, 4 * b - 2)
                    counts[value] += 1
                    checks['fundamental_plaquettes'] += 1
        assert counts[2] + counts[4 * b - 2] == 6 * b
        assert sum(counts.values()) == 6 * b ** 4
        checks['plaquette_counts'] += 2

        # N=12b is in the original period domain even when b=3.
        N = 12 * b
        assert N >= 36 and N % 3 == 0 and N % b == 0
        for y in itertools.product(range(b), repeat=3):
            for t in (0, N - 2, N - 1):
                x = y + (t,)
                fundamental = fundamental_exponent(x, 3, b, N)
                spin = b if t == N - 1 else 0
                effective_adjoint = (fundamental + spin) % (2 * b)
                assert effective_adjoint == (2 if y == (0, 0, 0) else 0)
                checks['thermal_shift_cases'] += 1
                for mu in range(3):
                    assert plaquette_exponent(x, mu, 3, b, N) == \
                        plaquette_exponent(x, mu, 3, b, N, False)
                    checks['thermal_plaquette_cases'] += 1
        # Actual coarse products at every temporal coarse starting cell.
        for t0 in range(0, N, b):
            value = sum(fundamental_exponent((0, 0, 0, t), 3, b, N)
                        for t in range(t0, t0 + b)) % (4 * b)
            assert value == (2 * b + (b if t0 + b == N else 0)) % (4 * b)
            checks['hard_gauge_products'] += 1

    for b in (3, 9, 27, 81, 243):
        proportion = Fraction(1, b ** 3)
        assert b ** 4 * Fraction(1, b ** 2) ** 2 == 1  # Q_b Q_b^dagger
        cb = Fraction(b - 1, 2 * b)
        assert 1 / (b * cb) == Fraction(2, b - 1)
        checks['normalization_identities'] += 2
        # z is the exact adjoint rotation eigenvalue, z^b=1.
        for m in (Fraction(0), Fraction(1, 2592), Fraction(-1, 2592),
                  Fraction(-1, b ** 5)):
            local = {0: m + 1, -1: Fraction(-1)}
            conjugate = {-k: v for k, v in local.items()}
            local_norm = polynomial_multiply(local, conjugate)
            full_norm = polynomial_add(
                {0: (1 - proportion) * m * m},
                polynomial_scale(local_norm, proportion))
            expected_norm = {
                0: m * m + 2 * (1 + m) * proportion,
                1: -(1 + m) * proportion,
                -1: -(1 + m) * proportion,
            }
            assert cyclotomic_reduce(full_norm, b) == cyclotomic_reduce(expected_norm, b)
            local_re = polynomial_scale(polynomial_add(local, conjugate), Fraction(1, 2))
            full_re = polynomial_add({0: (1 - proportion) * m},
                                     polynomial_scale(local_re, proportion))
            expected_re = {0: m + proportion, 1: -proportion / 2, -1: -proportion / 2}
            assert cyclotomic_reduce(full_re, b) == cyclotomic_reduce(expected_re, b)
            checks['full_wilson_polynomial_identities'] += 2
        if b >= 27:
            assert Fraction(20, b ** 5) < Fraction(1, 2592)
            checks['original_mass_cap_checks'] += 1

    source_records = json.loads((Path(__file__).parent / 'sharp_native_sources.json').read_text())
    if source_root is not None:
        for record in source_records['sources']:
            path = source_root / record['path']
            data = path.read_bytes()
            blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
            assert blob == record['git_blob_sha'], (record['path'], blob)
            checks['immutable_source_blobs'] += 1
    return {
        'status': 'passed',
        'checks_by_suite': dict(sorted(checks.items())),
        'counted_exact_assertions': sum(checks.values()),
        'literal_path_counts': path_counts,
        'literal_edge_traversals': edge_counts,
        'arithmetic': 'integers and fractions; cyclotomic polynomial identities',
        'scope': 'Finite native-path, full Wilson trial-vector, Haar-fiber-product and thermal-seam replay. No physical Haar integral, all-depth induction, or Lean proof.',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-root', type=Path)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    result = run(args.source_root)
    print(json.dumps(result, indent=2, sort_keys=True) if args.json else result)
