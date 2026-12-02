"""Exact physical scalar toron jets at zero bare mass, through degree eight."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm
from mpmath import iv
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_compact_ward_quadratic_residues import anisotropy, invariants


def angular_rule():
    radius, quartic, sextic, _, _ = invariants()
    denominator = lcm(983040, 368640, 102400, 153600)
    polynomial = ((denominator//983040)*radius**4
                  - (7*denominator//368640)*radius**2*quartic
                  + (7*denominator//102400)*quartic**2
                  + (denominator//153600)*radius*sextic)
    # On degree eight a product of centered differences of total order
    # eight is exactly the desired derivative times 2**8.
    weights = defaultdict(int)
    for degrees, coefficient in polynomial.items():
        slots = [i for i, degree in enumerate(degrees) if degree]
        for steps in product(*(range(degrees[i]+1) for i in slots)):
            point = [0]*12
            weight = int(coefficient)
            for i, step in zip(slots, steps, strict=True):
                degree = degrees[i]
                point[i] = 2*step-degree
                weight *= (-1)**(degree-step)*comb(degree, step)
            weights[tuple(point)] += weight

    # Equal column Gram matrices differ by an orthogonal color transform.
    # Total inversion acts trivially on the homogeneous degree-eight jet.
    shapes = {}
    grouped = defaultdict(int)
    for point, weight in weights.items():
        if not weight:
            continue
        gram = tuple(sum(point[4*k+i]*point[4*k+j] for k in range(3))
                     for i in range(4) for j in range(i, 4))
        if any(gram):
            shapes.setdefault(gram, point)
            grouped[gram] += weight
    return denominator*2**8, [(shapes[g], w) for g, w in grouped.items() if w]


def clifford():
    identity = np.eye(4, dtype=int)
    zero = 0*identity
    # Realification of the four-component Clifford representation.
    spatial = (
        [[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],
        [[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],
        [[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],
    )
    gamma = [np.block([[identity,zero],[zero,-identity]])]
    for entries in spatial:
        block = np.array(entries)
        gamma.append(np.block([[zero,block],[block.T,zero]]))
    for i, left in enumerate(gamma):
        for j, right in enumerate(gamma):
            assert np.array_equal(left@right+right@left, 2*(i == j)*np.eye(8))
    return gamma


def field(point, gamma):
    columns = np.array(point).reshape(3, 4).T
    norms = (columns*columns).sum(axis=1)
    full, electric = [], []
    for order in (0, 2, 4):
        source = np.zeros((3, 8, 8), dtype=int)
        time_source = source.copy()
        for i, j in combinations(range(4), 2):
            # Eight times the coefficient of the product of the two
            # scalar quaternion parts, after removing the cross product.
            scale = {0: 8, 2: -4*(norms[i]+norms[j]), 4: -(norms[i]-norms[j])**2}[order]
            curvature = np.cross(columns[i], columns[j])
            term = scale*curvature[:, None, None]*(gamma[i]@gamma[j])
            source += term
            if i == 0:
                time_source += term
        full.append(source)
        electric.append(time_source)

    vertices = []
    for i, (a, b, c) in enumerate(columns):
        generator = np.array([[0,-c,b],[c,0,-a],[-b,a,0]])
        square = generator@generator
        vertices.append((np.kron(generator, np.eye(8, dtype=int)), np.kron(generator, gamma[i]),
                         np.kron(square, np.eye(8, dtype=int)), np.kron(square, gamma[i])))
    return full, electric, vertices, norms


def scalar_numerators(data, z):
    full, electric, vertices, norms = data
    scale = 2*z*(z-1)
    wilson = [np.zeros((24, 24), dtype=int) for _ in range(3)]
    for axis, (linear, linear_gamma, square, square_gamma) in enumerate(vertices):
        difference, total = (z*z-1, z*z+1) if axis == 0 else (0, 2*z)
        first = -difference*linear + total*linear_gamma
        wilson[0] += 2*first
        wilson[1] += 2*(-total*square + difference*square_gamma)
        wilson[2] -= norms[axis]*first
    # All later matrix products use arbitrary-precision Python integers.
    matrices = [vertex.astype(object)*scale**j for j, vertex in enumerate(wilson)]
    diagonal = np.tile([z]*4+[-1]*4, 3)[:, None]
    response = []
    for j in range(5):
        rhs = np.zeros((24, 8), dtype=object)
        if j % 2 == 0:
            rhs = full[j//2].reshape(24, 8).astype(object)*scale**j
        for k in range(1, min(j, 3)+1):
            rhs -= matrices[k-1]@response[j-k]
        response.append(diagonal*rhs)

    return tuple(-sum((sink[j//2]*response[4-j].reshape(3, 8, 8).transpose(0, 2, 1)).sum()*scale**j
                      for j in (0, 2, 4)) for sink in (full, electric))


def main():
    denominator, rule = angular_rule()
    gamma = clifford()
    # Discard rank-one arrays: their two clovers vanish at all radii.
    fields = []
    for point, weight in rule:
        data = field(point, gamma)
        if data[0][0].any():
            fields.append((data, weight))
    for z in (*range(2, 9), *range(-1, -8, -1)):
        sums = [0, 0]
        for data, weight in fields:
            for i, value in enumerate(scalar_numerators(data, z)):
                sums[i] += weight*value
        # Both source polynomials carry the integer factor 8. The real
        # spin representation doubles the trace. Clearing the four powers
        # of 2z(z-1) and the free denominator contributes the remaining 16.
        common = denominator*2048*z**4*(z-1)**5
        x = Fraction(-4*z, (z-1)**2)
        assert Fraction(sums[0], common) == -Fraction(117,8)-23*x+2*x*x
        assert Fraction(sums[1], common) == -Fraction(197,16)-Fraction(77,4)*x+12*x*x
    # The companion winding checker proves these two neutral-norm endpoints.
    iv.dps = 40
    norm = iv.mpf(['3.48465334508609', '3.48465334508612'])
    limit = (-anisotropy()-iv.mpf(44)/9)/(12*norm)
    assert iv.mpf('-0.134396732336060') < limit < iv.mpf('-0.134396732336057')
    print('Both signed octic symbols passed 14 exact polynomial evaluations.')
    print('Projected harmonic coefficient:', limit)


if __name__ == '__main__':
    main()
