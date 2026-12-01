"""Independent exact symmetry audit; Python standard library only.

Human operator: Li Botao. AI author: GPT-6 Astra Pro, symmetry_audit agent.
Issue #110. These finite identities do not certify an interacting RG norm.
Run: python3 -I -B path/to/verify_symmetry.py [--output certificate.json]
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import hashlib
import json


# Gaussian integers, represented by exact pairs (real part, imaginary part).
def zadd(a, b):
    return a[0] + b[0], a[1] + b[1]


def zmul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def zconj(a):
    return a[0], -a[1]


def zmat(a):
    return [[(v, 0) if isinstance(v, int) else v for v in row] for row in a]


def ztranspose(a):
    return [list(row) for row in zip(*a)]


def zscale(c, a):
    return [[zmul(c, v) for v in row] for row in a]


def zproduct(a, b):
    return [[sum_z(zmul(a[i][k], b[k][j]) for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def sum_z(values):
    out = (0, 0)
    for value in values:
        out = zadd(out, value)
    return out


def exact_clifford():
    """Rebuild the pinned gamma and C matrices without the upstream verifier."""
    eye = zmat([[int(i == j) for j in range(4)] for i in range(4)])
    gamma = [zmat([[int(i == j)*(1 if i < 2 else -1)
                    for j in range(4)] for i in range(4)])]
    pauli = [zmat([[0, 1], [1, 0]]),
             zmat([[0, (0, -1)], [(0, 1), 0]]), zmat([[1, 0], [0, -1]])]
    for sigma in pauli:
        gamma.append([[((0, 0) if (i < 2) == (j < 2) else
                       zmul((0, 1 if i < 2 else -1), sigma[i % 2][j % 2]))
                      for j in range(4)] for i in range(4)])
    epsilon = [[0, 1], [-1, 0]]
    charge = zmat([[0 if (i < 2) == (j < 2) else epsilon[i % 2][j % 2]
                   for j in range(4)] for i in range(4)])
    assert ztranspose(charge) == zscale((-1, 0), charge)
    assert zproduct(ztranspose(charge), charge) == eye
    for mu in range(4):
        assert zproduct(ztranspose(gamma[mu]), charge) == zscale((-1, 0), zproduct(charge, gamma[mu]))
        for nu in range(4):
            a, b = zproduct(gamma[mu], gamma[nu]), zproduct(gamma[nu], gamma[mu])
            assert [[zadd(a[i][j], b[i][j]) for j in range(4)] for i in range(4)] == zscale((2*int(mu == nu), 0), eye)
    words = []
    for k in range(5):
        for indices in combinations(range(4), k):
            mat = eye
            for mu in indices:
                mat = zproduct(mat, gamma[mu])
            sign = -((-1)**(k*(k+1)//2))
            cm = zproduct(charge, mat)
            assert ztranspose(cm) == zscale((sign, 0), cm)
            words.append((indices, mat, sign))
    for ia, (_, a, _) in enumerate(words):
        for ib, (_, b, _) in enumerate(words):
            hs = sum_z(zmul(zconj(a[i][j]), b[i][j]) for i in range(4) for j in range(4))
            assert hs == (4*int(ia == ib), 0)
    # A single-axis reflection has a C-preserving complex Pin lift i*product_{nu != mu} gamma_nu.
    for mu in range(4):
        lift = eye
        for nu in range(4):
            if nu != mu:
                lift = zproduct(lift, gamma[nu])
        lift = zscale((0, 1), lift)
        assert zproduct(lift, lift) == eye
        assert zproduct(zproduct(ztranspose(lift), charge), lift) == charge
        for nu in range(4):
            assert zproduct(zproduct(lift, gamma[nu]), lift) == zscale((-1 if nu == mu else 1, 0), gamma[nu])
    return [idx for idx, _, sign in words if sign == -1], [idx for idx, _, sign in words if sign == 1]


def wedge(indices, perm, signs):
    out = [perm[i] for i in indices]
    sign = (-1)**sum(out[i] > out[j] for i in range(len(out)) for j in range(i+1, len(out)))
    for i in indices:
        sign *= signs[i]
    return tuple(sorted(out)), sign


def tensor_basis(mass, deriv):
    planes = list(combinations(range(4), 2))
    return ([('vacuum',)] + [('mass', x) for x in mass]
            + [('derivative', x, rho) for x in deriv for rho in range(4)]
            + [('gauge', planes[i], planes[j]) for i in range(6) for j in range(i, 6)])


def transformed(term, perm, signs):
    if term[0] == 'vacuum':
        return term, 1
    idx, sign = wedge(term[1], perm, signs)
    if term[0] == 'mass':
        return ('mass', idx), sign
    if term[0] == 'derivative':
        return ('derivative', idx, perm[term[2]]), sign*signs[term[2]]
    idx2, sign2 = wedge(term[2], perm, signs)
    left, right = sorted((idx, idx2))
    return ('gauge', left, right), sign*sign2


def rank(columns, n):
    rows = [[c.get(i, F(0)) for c in columns] for i in range(n)]
    pivots = 0
    for col in range(len(columns)):
        at = next((i for i in range(pivots, n) if rows[i][col]), None)
        if at is None:
            continue
        rows[pivots], rows[at] = rows[at], rows[pivots]
        scale = rows[pivots][col]
        rows[pivots] = [v/scale for v in rows[pivots]]
        for i in range(n):
            if i != pivots and rows[i][col]:
                scale = rows[i][col]
                rows[i] = [x-scale*y for x, y in zip(rows[i], rows[pivots])]
        pivots += 1
    return pivots


def projectors(basis, thermal):
    groups = [(perm, signs)
              for perm in permutations(range(4)) if not thermal or perm[0] == 0
              for signs in product((-1, 1), repeat=4)]
    lookup = {b: i for i, b in enumerate(basis)}
    columns = []
    for term in basis:
        out = Counter()
        for perm, signs in groups:
            target, sign = transformed(term, perm, signs)
            out[lookup[target]] += sign
        columns.append({i: F(v, len(groups)) for i, v in out.items() if v})
    for col in columns:
        twice = Counter()
        for j, val in col.items():
            for i, val2 in columns[j].items():
                twice[i] += val*val2
        assert {i: v for i, v in twice.items() if v} == col
        for perm, signs in groups:
            rotated = Counter()
            for j, val in col.items():
                target, sign = transformed(basis[j], perm, signs)
                rotated[lookup[target]] += sign*val
            assert {i: v for i, v in rotated.items() if v} == col
    dimensions = {}
    for sector in ('vacuum', 'mass', 'derivative', 'gauge'):
        dimensions[sector] = rank([col for term, col in zip(basis, columns) if term[0] == sector], len(basis))
    dimensions['total'] = rank(columns, len(basis))
    assert dimensions == ({'vacuum': 1, 'mass': 1, 'derivative': 2, 'gauge': 2, 'total': 6}
                          if thermal else {'vacuum': 1, 'mass': 1, 'derivative': 1, 'gauge': 1, 'total': 4})
    nonzero = []
    for term, col in zip(basis, columns):
        if col:
            nonzero.append({'input': term, 'image': [{'coefficient': str(val), 'tensor': basis[i]} for i, val in sorted(col.items())]})
    return {'group_order': len(groups), 'invariant_dimensions': dimensions,
            'idempotence_checked': True, 'all_group_elements_checked': True,
            'nonzero_columns': nonzero}


def matmul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def trans(a):
    return [list(row) for row in zip(*a)]


def eye3():
    return [[F(int(i == j)) for j in range(3)] for i in range(3)]


def matadd(a, b, scale=F(1)):
    return [[a[i][j] + scale*b[i][j] for j in range(3)] for i in range(3)]


def matscale(scale, a):
    return [[scale*v for v in row] for row in a]


def rotation(q):
    w, x, y, z = q
    assert sum(v*v for v in q) == 1
    out = [[w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
           [2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)],
           [2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z]]
    assert matmul(out, trans(out)) == eye3()
    return out


def centered_block():
    """Exact Gram and Jensen identities on the complete centered 3^4 cell."""
    first = rotation((F(3, 5), F(4, 5), F(0), F(0)))
    second = rotation((F(5, 13), F(0), F(12, 13), F(0)))
    links = {((0, 0, 0, 0), 1): first, ((0, 1, 0, 0), 2): second}
    sites = list(product((-1, 0, 1), repeat=4))
    orders = list(permutations(range(4)))
    paths = []
    for order in orders:
        blocks = []
        for site in sites:
            point = [0]*4
            value = eye3()
            for mu in order:
                if site[mu] == 1:
                    value = matmul(value, links.get((tuple(point), mu), eye3()))
                    point[mu] += 1
                elif site[mu] == -1:
                    point[mu] -= 1
                    value = matmul(value, trans(links.get((tuple(point), mu), eye3())))
            assert tuple(point) == site
            assert matmul(value, trans(value)) == eye3()
            blocks.append(matscale(F(1, 9), value))
        gram = [[F(0)]*3 for _ in range(3)]
        for value in blocks:
            gram = matadd(gram, matmul(value, trans(value)))
        assert gram == eye3()
        paths.append(blocks)
    mean = []
    for j in range(len(sites)):
        block = [[F(0)]*3 for _ in range(3)]
        for path in paths:
            block = matadd(block, path[j], F(1, len(paths)))
        mean.append(block)
    assert mean[sites.index((0, 0, 0, 0))] == matscale(F(1, 9), eye3())
    gram = [[F(0)]*3 for _ in range(3)]
    variance = [[F(0)]*3 for _ in range(3)]
    nonroot = [[F(0)]*3 for _ in range(3)]
    for j, block in enumerate(mean):
        gram = matadd(gram, matmul(block, trans(block)))
        if sites[j] != (0, 0, 0, 0):
            nonroot = matadd(nonroot, matmul(block, trans(block)))
        for path in paths:
            diff = matadd(path[j], block, F(-1))
            variance = matadd(variance, matmul(diff, trans(diff)), F(1, len(paths)))
    assert gram == matadd(matscale(F(1, 81), eye3()), nonroot)
    assert eye3() == matadd(gram, variance)
    assert gram != eye3()  # Averaging Q does not preserve its old coisometry.
    return {'sites': len(sites), 'path_orders': len(orders), 'fine_majorana_coordinates': 972,
            'coarse_majorana_coordinates': 12,
            'mean_color_gram': [[str(v) for v in row] for row in gram],
            'root_coefficient': '1/9', 'gram_lower_bound': '1/81', 'gram_upper_bound': '1',
            'mean_not_coisometric': True, 'lower_bound_gram_identity_checked': True,
            'upper_bound_jensen_identity_checked': True,
            'polar_correction': 'proved by functional calculus in symmetry_audit.md; not numerically approximated'}


def global_tag_obstruction():
    density = {}
    for x, y in product((-1, 1), repeat=2):
        k = sum((1+F(s*x, 2))*(1+F(s*y, 2)) for s in (-1, 1))/2
        assert k == 1+F(x*y, 4) and k > 0
        density[x, y] = k
    norm = sum(density.values())/4
    mx = sum(x*k for (x, _), k in density.items())/4
    my = sum(y*k for (_, y), k in density.items())/4
    mxy = sum(x*y*k for (x, y), k in density.items())/4
    assert (norm, mx, my, mxy) == (1, 0, 0, F(1, 4))
    for x, y in product((-1, 1), repeat=2):
        local = (sum(1+F(s*x, 2) for s in (-1, 1))/2
                 * sum(1+F(s*y, 2) for s in (-1, 1))/2)
        assert local == 1
    return {'normalization': str(norm), 'one_site_means': [str(mx), str(my)],
            'global_tag_connected_correlation': str(mxy),
            'independent_local_tags_connected_correlation': '0',
            'separation': 'arbitrary; no distance enters this exact counterexample'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    mass, deriv = exact_clifford()
    basis = tensor_basis(mass, deriv)
    assert len(basis) == 68
    result = {
        'schema': 1, 'claim_scope': 'exact finite symmetry, tensor projectors and centered-block Gram identities only',
        'source_commit': '82be13a88f2fc0b8f30fa39f2201da0fc538b63f',
        'upstream_commit': '3456e5e75cf8d4cd558955a5c7638fba2d68f464',
        'raw_dimensions': {'vacuum': 1, 'mass': 6, 'derivative': 40, 'gauge': 21, 'total': 68},
        'clifford_mass_index_sets': mass, 'clifford_derivative_index_sets': deriv,
        'clifford_basis_orthogonality_and_C_transposes': True,
        'C_preserving_single_axis_Pin_lifts': True,
        'thermal': projectors(basis, True), 'fully_hypercubic': projectors(basis, False),
        'centered_block': centered_block(), 'global_tag_obstruction': global_tag_obstruction(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'excluded_claims': ['old retained action has ordinary coordinate covariance',
                            'new gauge-block kernel has been supplied',
                            'uniform interacting RG norm', 'critical mass trajectory',
                            'new construction score', 'Lean kernel verification']}
    encoded = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_text(encoded)
    print(json.dumps({'status': 'PASS', 'raw_dimension': 68,
                      'thermal_invariants': 6, 'hypercubic_invariants': 4,
                      'global_tag_connected_correlation': '1/4',
                      'centered_block_gram': ['1/81', '1']}, sort_keys=True))


if __name__ == '__main__':
    main()
