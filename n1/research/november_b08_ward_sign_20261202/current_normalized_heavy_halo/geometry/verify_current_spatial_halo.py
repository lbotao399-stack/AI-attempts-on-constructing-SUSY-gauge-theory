#!/usr/bin/env python3
"""Exact geometry, source-constant, and fetched-source replay.

Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/halo_geometry.
The finite geometry replay supplements the all-volume proof.
No interacting gauge integral is evaluated.
"""

import argparse
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path


def enumerate_incident_plaquettes(radius, period=None):
    if period is None:
        bases = range(-radius - 1, radius + 2)

        def distance(vertex):
            return sum(abs(coordinate) for coordinate in vertex)
    else:
        bases = range(period)

        def distance(vertex):
            return sum(min(coordinate % period, (-coordinate) % period)
                       for coordinate in vertex)

    counts = []
    for first, second in itertools.combinations(range(3), 2):
        count = 0
        for base in itertools.product(bases, repeat=3):
            vertices = []
            for first_step, second_step in itertools.product((0, 1), repeat=2):
                vertex = list(base)
                vertex[first] += first_step
                vertex[second] += second_step
                vertices.append(tuple(vertex))
            if min(map(distance, vertices)) <= radius:
                count += 1
        counts.append(count)
    return counts


def polynomial_product(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def polynomial_sum(*polynomials):
    result = [0] * max(map(len, polynomials))
    for polynomial in polynomials:
        for index, coefficient in enumerate(polynomial):
            result[index] += coefficient
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-cache', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    source_cache = args.source_cache

    manifest = json.loads((root / 'source_manifest.json').read_text())
    source_receipts = []
    if source_cache is not None:
        for source in manifest['sources']:
            content = (source_cache / source['key']).read_bytes()
            blob = hashlib.sha1(b'blob ' + str(len(content)).encode('ascii')
                                + b'\0' + content).hexdigest()
            digest = hashlib.sha256(content).hexdigest()
            assert blob == source['git_blob_sha'], source['key']
            assert digest == source['sha256'], source['key']
            assert len(content) == source['byte_length'], source['key']
            source_receipts.append({
                'path': source['path'], 'commit': source['commit'],
                'git_blob_sha': blob, 'sha256': digest, 'bytes': len(content),
            })

    geometry_receipts = []
    for radius in (0, 1, 2, 6, 8):
        counts = enumerate_incident_plaquettes(radius)
        expected = 2 * (radius + 1) * (radius + 2) * (2 * radius + 3)
        assert sum(counts) == expected
        assert len(set(counts)) == 1
        geometry_receipts.append({
            'radius': radius, 'per_orientation': counts, 'total': expected,
        })
    periodic_counts = enumerate_incident_plaquettes(6, period=36)
    assert periodic_counts == [560, 560, 560]

    # Derive the rational generating-function numerator by finite differences.
    halo_counts = [4 * r**3 + 90 * r**2 + 674 * r + 1680
                   for r in range(8)]
    from_sequence = polynomial_product(halo_counts, [1, -4, 6, -4, 1])[:8]
    assert from_sequence[4:] == [0, 0, 0, 0]
    # Independently clear the denominators of the four moment terms in (11).
    from_moments = polynomial_sum(
        polynomial_product([1680], [1, -3, 3, -1]),
        polynomial_product([0, 674], [1, -2, 1]),
        polynomial_product([0, 90, 90], [1, -1]),
        [0, 4, 16, 4],
    )
    assert from_moments == from_sequence[:4] == [1680, -4272, 3708, -1092]

    assert Fraction(16, 5) * 2640 + Fraction(39, 2) == Fraction(16935, 2)
    assert Fraction(16, 5) * 80 + Fraction(9, 2) == Fraction(521, 2)
    assert Fraction(16, 5) * 2240 + Fraction(39, 2) == Fraction(14375, 2)
    assert Fraction(16, 5) * 64 + Fraction(9, 2) == Fraction(2093, 10)
    assert 8 * 120**2 == 115200
    assert 8 * 1680 == 13440
    assert 900 * 8 * 1680 == 12096000

    receipt = {
        'human_operator': 'Li Botao',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/halo_geometry',
        'scope': 'Exact spatial geometry, rational constants, and fetched source bytes; no interacting integral.',
        'command': ['python', *sys.argv],
        'source_audit': {
            'performed': source_cache is not None,
            'detail': ('All manifest cache files were required and rehashed.'
                       if source_cache is not None else
                       'Not run: supply --source-cache PATH to audit the fetched source bytes.'),
        },
        'sources': source_receipts,
        'infinite_spatial_geometry': geometry_receipts,
        'periodic_spatial_geometry': {
            'period': 36, 'radius': 6, 'per_orientation': periodic_counts,
            'total': sum(periodic_counts),
        },
        'distance_weight_generating_numerator': from_moments,
        'constants': {
            'source_plane_constant': '16935/2',
            'source_plane_log_beta': '521/2',
            'full_current_constant': '14375/2',
            'full_current_log_beta': '2093/10',
            'bad_plaquette_action_factor': 115200,
            'spatial_adjoint_chord_sum_factor': 13440,
            'spatial_smooth_repair_factor_before_1_minus_1_over_sqrt3': 12096000,
        },
        'proof_files': {},
    }
    for filename in ('current_spatial_halo.md', 'temporal_cut_comparison.md'):
        content = (root / filename).read_bytes()
        receipt['proof_files'][filename] = {
            'bytes': len(content), 'sha256': hashlib.sha256(content).hexdigest(),
        }
    serialized = json.dumps(receipt, indent=2) + '\n'
    if args.output is not None:
        args.output.write_text(serialized)
    print(serialized, end='')


if __name__ == '__main__':
    main()
