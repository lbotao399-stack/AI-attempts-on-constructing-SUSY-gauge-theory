#!/usr/bin/env python3
"""Independent complete-source support and paired-Gram review.

The finite local enumeration covers every connected <=4-plaquette shape
after lifting to the infinite lattice, which is valid for N>=36.
It does not compute a physical gauge integral.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
COUNTS = defaultdict(int)


def require(group, condition):
    COUNTS[group] += 1
    assert condition, (group, COUNTS[group])


def shift(point, direction, amount=1, period=None):
    point = list(point)
    point[direction] += amount
    if period is not None:
        point[direction] %= period
    return tuple(point)


def boundary(plaquette):
    point, a, b = plaquette
    return frozenset(((point, a), (point, b), (shift(point, a), b),
                      (shift(point, b), a)))


def neighbours(plaquette):
    answer = set()
    for point, direction in boundary(plaquette):
        for other in range(4):
            if other == direction:
                continue
            a, b = sorted((direction, other))
            answer.add((point, a, b))
            answer.add((shift(point, other, -1), a, b))
    return answer - {plaquette}


def clover_boundary(point, first, second, period):
    paths = (((first, 1), (second, 1), (first, -1), (second, -1)),
             ((second, 1), (first, -1), (second, -1), (first, 1)),
             ((first, -1), (second, -1), (first, 1), (second, 1)),
             ((second, -1), (first, 1), (second, 1), (first, -1)))
    answer = set()
    for path in paths:
        current = point
        edges = set()
        for direction, amount in path:
            after = shift(current, direction, amount, period)
            edges.add((current if amount == 1 else after, direction))
            current = after
        assert current == point and len(edges) == 4
        answer.add(frozenset(edges))
    return answer


def main():
    origin = ((0, 0, 0, 0), 0, 1)
    level = {frozenset((origin,))}
    shape_counts = []
    for size in range(1, 5):
        shape_counts.append(len(level))
        next_level = set()
        for faces in level:
            edges = frozenset()
            for face in faces:
                edges ^= boundary(face)
            require('no_closed_four_face_component', bool(edges))
            if size < 4:
                adjacent = set().union(*(neighbours(face) for face in faces)) - set(faces)
                for face in adjacent:
                    next_level.add(faces | {face})
        level = next_level

    for n in (36, 39):
        probe = set()
        for a, b in combinations(range(4), 2):
            probe |= clover_boundary((0, 0, 0, 0), a, b, n)
        magnetic = set()
        electric = set()
        current = set()
        for spatial in product((0, 1, n-1), repeat=3):
            for time in (n//3-1, n//3+1):
                for a, b in combinations((1, 2, 3), 2):
                    magnetic |= clover_boundary((time,) + spatial, a, b, n)
                for b in (1, 2, 3):
                    electric |= clover_boundary((time,) + spatial, 0, b, n)
            for a, b in combinations(range(4), 2):
                current |= clover_boundary((n//3,) + spatial, a, b, n)
        require('original_separated_support', not (magnetic & electric))
        require('original_separated_support', not (magnetic & current))
        require('original_separated_support', not (probe & (magnetic | electric | current)))
        probe_edges = set().union(*probe)
        other_edges = set().union(*(magnetic | electric | current))
        require('original_separated_support', not (probe_edges & other_edges))
        # Every backward spatial clover stays on its base slice. Other
        # spatial translates have the same time/plane exclusion, so this
        # finite check is not substituted for translation uniformity.
        require('original_separated_support', all(
            all(edge[0][0] in (n//3-1, n//3+1) and edge[1] != 0 for edge in face)
            for face in magnetic))

    # Build an arbitrary real symmetric six-family Gram, impose exactly
    # the eight source-support equations, then derive all contractions by
    # independent tensor-index sums.
    gram = sp.Matrix(6, 6, lambda i,j: sp.Symbol('h_%d_%d' % tuple(sorted((i,j))), real=True))
    # Family order: s1,s2,c1,c2,tau1,tau2.
    replacements = {}
    for i in (0, 1):
        for j in (0, 1):
            replacements[gram[i,4+j]] = -gram[4+i,4+j]
            replacements[gram[2+j,4+i]] = -gram[i,2+j]
    original_numerator = sp.zeros(6)
    original_determinant = sp.zeros(6)
    original_numerator[1,4] = 1
    original_numerator[0,5] = -1
    original_determinant[2,5] = 1
    original_determinant[3,4] = -1
    kernels = (original_numerator, original_determinant)
    paired = tuple((item + item.T)/2 for item in kernels)
    def inner(first, second):
        return sp.expand(sum(first[i,j]*second[k,l]*gram[i,k]*gram[j,l]
                             for i,j,k,l in product(range(6), repeat=4))).subs(replacements, simultaneous=True)
    original = sp.Matrix(2,2,lambda i,j: sp.expand(inner(kernels[i],kernels[j])))
    symmetric = sp.Matrix(2,2,lambda i,j: sp.expand(inner(paired[i],paired[j])))
    require('paired_full_signed_algebra', sp.expand(symmetric[0,1]) == 0)
    expected11 = original[0,0]/2 + gram[4,5]**2-gram[4,4]*gram[5,5]
    expected22 = (original[1,1]+gram[1,2]**2+gram[0,3]**2-2*gram[0,2]*gram[1,3])/2
    require('paired_full_signed_algebra', sp.expand(symmetric[0,0]-expected11) == 0)
    require('paired_full_signed_algebra', sp.expand(symmetric[1,1]-expected22) == 0)
    require('paired_full_signed_algebra', sp.expand(original[0,1]) != 0)
    for i,j in product(range(2),repeat=2):
        difference = inner((kernels[i]-kernels[i].T)/2, (kernels[j]-kernels[j].T)/2)
        require('paired_full_signed_algebra', sp.expand(original[i,j]-symmetric[i,j]-difference) == 0)

    proof = HERE.parent / 'orientation/pointwise_reality_and_history_pairing.md'
    verifier = HERE.parent / 'orientation/verify_pointwise_reality_and_history_pairing.py'
    result = {'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root',
              'input_commit': '0325a3c896573496f97788d120467392999c42d0',
              'group_count': len(COUNTS), 'groups': dict(COUNTS),
              'internal_assertions': sum(COUNTS.values()),
              'connected_shapes_with_fixed_face_by_size_1_to_4': shape_counts,
              'original_support_periods_checked': [36,39],
              'full_original_paired_Haar_off_diagonal': '0',
              'physical_weighted_off_diagonal_claimed_zero': False,
              'physical_endpoints_evaluated': 0,
              'proof_sha256': sha256(proof.read_bytes()).hexdigest(),
              'author_verifier_sha256': sha256(verifier.read_bytes()).hexdigest(),
              'review_verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
