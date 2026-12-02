#!/usr/bin/env python3
"""Exact full-Fock algebra for the signed original electric–magnetic form.

Fixtures retain six canonical modes, 64 occupations and four native outputs.
They verify operator identities; no physical Haar integral is approximated.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import sympy as sp

CHECKS = Counter()

def check(value, label):
    CHECKS[label] += 1
    if not value:
        raise AssertionError(label)

def expand(value):
    return value.applyfunc(sp.expand)

def zero(value, label):
    check(expand(value) == sp.zeros(*value.shape), label)

def annihilators():
    result = []
    for mode in range(6):
        entries = {}
        for occupation in range(64):
            if occupation & (1 << mode):
                entries[occupation ^ (1 << mode), occupation] = (
                    (-1) ** (occupation & ((1 << mode) - 1)).bit_count())
        result.append(sp.SparseMatrix(64, 64, entries))
    return result

def native_frame():
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    gamma0 = sp.diag(1, 1, -1, -1)
    spatial = [sp.BlockMatrix([[sp.zeros(2), sp.I * p],
                               [-sp.I * p, sp.zeros(2)]]).as_explicit()
               for p in sigma]
    gamma = [gamma0] + spatial
    for i in range(4):
        for j in range(4):
            zero(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                 - 2 * (i == j) * sp.eye(4), 'full Clifford relations')
    for p in sigma:
        zero(epsilon * p.T + p * epsilon, 'creator spin identity')
    planes = [spatial[i] * spatial[j] for i, j in combinations(range(3), 2)]
    return epsilon, gamma0, spatial, planes

def gluino(cs, root, epsilon):
    normalized = [[sum((root[a, b] * cs[2 * b + r] for b in range(3)),
                       sp.zeros(64)) for r in range(2)] for a in range(3)]
    return [[sum((epsilon[r, s] * normalized[a][s].adjoint()
                  for s in range(2)), sp.zeros(64)) for r in range(2)]
            + normalized[a] for a in range(3)]

def apply(matrix, column):
    return [expand(sum((matrix[a, b] * column[b] for b in range(4)),
                       sp.zeros(64))) for a in range(4)]

def magnetic(gluino_rows, fields, planes):
    result = [sp.zeros(64) for _ in range(4)]
    for p in range(3):
        for color in range(3):
            rows = apply(planes[p], gluino_rows[color])
            result = [x + fields[p, color] * y for x, y in zip(result, rows)]
    return [expand(x) for x in result]

def inner(first, second, weight):
    return expand(sum((weight[a, b] * first[a].adjoint() * second[b]
                       for a in range(4) for b in range(4)), sp.zeros(64)))

def connection(cs, root, tangent, pairing_tangent):
    coefficient = sp.kronecker_product(root.inv() * tangent, sp.eye(2))
    number = sum((coefficient[i, j] * cs[i].adjoint() * cs[j]
                  for i in range(6) for j in range(6)), sp.zeros(64))
    full_root = sp.kronecker_product(root, sp.eye(2))
    coefficient = full_root.T * pairing_tangent * full_root
    pairing = sum((coefficient[i, j] * cs[i] * cs[j]
                   for i in range(6) for j in range(6)), sp.zeros(64))
    return expand((number - number.adjoint()) / 2
                  - (pairing - pairing.adjoint()) / 4)

def coefficient_fixtures(cs, epsilon, gamma0, spatial, planes):
    roots = [sp.eye(3), sp.Matrix([[7, 1, 0], [1, 6, 1], [0, 1, 5]]) / 8,
             sp.Matrix([[5, 1, 1], [1, 6, -1], [1, -1, 7]]) / 8]
    fields_list = [sp.Matrix([[1, 2, 3], [-1, 3, 1], [2, -2, 4]]) / 5,
                   sp.Matrix([[0, 1, -2], [3, 2, 1], [-1, 1, 2]]) / 7]
    nonzero = 0
    for root, fields in product(roots, fields_list):
        rows = gluino(cs, root, epsilon)
        mag = magnetic(rows, fields, planes)
        for i, color in product(range(3), range(3)):
            principal = apply(2 * gamma0 * spatial[i], rows[color])
            im = inner(principal, mag, sp.eye(4))
            gm = inner(principal, mag, gamma0)
            zero(im - im.adjoint(), 'identity readout first-order cancellation')
            zero(gm + gm.adjoint(), 'gamma readout antisymmetric coefficient')
            check(gm != sp.zeros(64), 'retained nonzero gamma coefficient')
            nonzero += 1
            zero(inner(principal, principal, sp.eye(4))
                 - 8 * (root * root.T)[color, color] * sp.eye(64),
                 'complete principal CAR square')
    return nonzero

def differentiated_fixture(cs, epsilon, gamma0, spatial, planes):
    root = sp.Matrix([[7, 1, 0], [1, 6, 1], [0, 1, 5]]) / 8
    fields = sp.Matrix([[1, 2, 3], [-1, 3, 1], [2, -2, 4]]) / 5
    rows = gluino(cs, root, epsilon)
    mag = magnetic(rows, fields, planes)
    remainder = [sp.zeros(64) for _ in range(4)]
    identity_derivative = sp.zeros(64)
    weighted_derivative = sp.zeros(64)
    gamma_derivative = sp.zeros(64)
    weight = 2 * sp.eye(4) + gamma0 / 3
    for i, color in product(range(3), range(3)):
        tangent = sp.zeros(3)
        tangent[color, color] = sp.Rational(i + 1, 13)
        tangent[color, (color + 1) % 3] = sp.Rational(1, 17)
        tangent[(color + 1) % 3, color] = sp.Rational(1, 17)
        check(root * tangent != tangent * root, 'noncommuting metric tangent')
        dfields = sp.Matrix(3, 3, lambda a, b:
                            sp.Rational((a + 1) * (b + 2) - i - color, 19))
        drows = gluino(cs, tangent, epsilon)
        dmag = [x + y for x, y in zip(magnetic(drows, fields, planes),
                                     magnetic(rows, dfields, planes))]
        principal = apply(2 * gamma0 * spatial[i], rows[color])
        dprincipal = apply(2 * gamma0 * spatial[i], drows[color])
        pairing_tangent = sp.zeros(6)
        for a, b in combinations(range(6), 2):
            pairing_tangent[a, b] = sp.Rational((a + 1) - (b + 1), 31)
            if (a + b + i + color) % 3 == 0:
                pairing_tangent[a, b] += sp.I * sp.Rational(1, 37)
            pairing_tangent[b, a] = -pairing_tangent[a, b]
        conn = connection(cs, root, tangent, pairing_tangent)
        zero(conn + conn.adjoint(), 'complete skew connection')
        check(conn != sp.zeros(64), 'full connection retained')
        pk = [x * conn for x in principal]
        kp = [conn * x for x in principal]
        gdp = apply(gamma0, dprincipal)
        gcomm = apply(gamma0, [x - y for x, y in zip(pk, kp)])
        local = [expand((dp - gd + x + y + gc) / 2)
                 for dp, gd, x, y, gc in zip(dprincipal, gdp, pk, kp, gcomm)]
        ordered = [pk[a] if a < 2 else dprincipal[a] + kp[a] for a in range(4)]
        for first, second in zip(local, ordered):
            zero(first - second, 'complete creator and annihilator ordering')
        remainder = [x + y for x, y in zip(remainder, local)]
        di = inner(dprincipal, mag, sp.eye(4)) + inner(principal, dmag, sp.eye(4))
        zero(di - di.adjoint(), 'differentiated identity cancellation')
        identity_derivative += di
        dw = inner(dprincipal, mag, weight) + inner(principal, dmag, weight)
        weighted_derivative += dw
        gamma_derivative += (inner(dmag, principal, weight)
                             + inner(mag, dprincipal, weight)
                             - inner(dprincipal, mag, weight)
                             - inner(principal, dmag, weight))
    whole = expand(-identity_derivative + inner(remainder, mag, sp.eye(4))
                   + inner(mag, remainder, sp.eye(4)))
    zero(whole - whole.adjoint(), 'whole signed zero-order Hermitian form')
    check(whole != sp.zeros(64), 'complete derivative and cubic form retained')
    weighted = expand(-weighted_derivative + inner(remainder, mag, weight)
                      + inner(mag, remainder, weight))
    zero(weighted - weighted.adjoint() - gamma_derivative,
         'weighted zero-order and first-order adjoint consistency')
    return {'zero_order_nonzero_entries': len(whole.todok()),
            'weighted_zero_order_nonzero_entries': len(weighted.todok())}

def transported_fixture(cs, epsilon, gamma0, spatial, planes):
    rows = gluino(cs, sp.eye(3), epsilon)
    fields = sp.eye(3)
    mag = magnetic(rows, fields, planes)
    transfer = sp.diag(*[1 + sp.Rational(sum((mode + 1) * ((occupation >> mode) & 1)
                                             for mode in range(6)), 64)
                         for occupation in range(64)])
    results = []
    for power, i, color in product((1, 2, 3), range(3), range(3)):
        principal = apply(2 * gamma0 * spatial[i], rows[color])
        tp = transfer ** power
        for weight in (sp.eye(4), 2 * sp.eye(4) + gamma0 / 3):
            actual = inner(mag, [tp * x for x in principal], weight)
            actual -= inner(principal, [tp * x for x in mag], weight)
            expected = inner(mag, [tp * x - x * tp for x in principal], weight)
            expected -= inner(principal, [tp * x - x * tp for x in mag], weight)
            expected -= (sp.Rational(0) if weight == sp.eye(4) else sp.Rational(2, 3)) * inner(principal, mag, gamma0) * tp
            zero(actual - expected, 'entire intervening-transfer commutators')
            if weight == sp.eye(4) and actual != sp.zeros(64):
                results.append({'power': power, 'direction': i,
                                'color': color, 'nonzero_entries': len(actual.todok())})
        for column in (principal, mag):
            for x in column:
                telescoped = sum((transfer ** j * (transfer * x - x * transfer)
                                  * transfer ** (power - 1 - j)
                                  for j in range(power)), sp.zeros(64))
                zero(tp * x - x * tp - telescoped,
                     'all finite transfer-commutator summands')
    check(bool(results), 'local CAR does not remove intervening transfer')
    return results

def clover_incidence():
    result = []
    for period in (5, 6):
        origin = (0, 0, 0)
        occurrences = Counter()
        for base in product(range(period), repeat=3):
            for i, j in combinations(range(3), 2):
                for path in (((i, 1), (j, 1), (i, -1), (j, -1)),
                             ((j, 1), (i, -1), (j, -1), (i, 1)),
                             ((i, -1), (j, -1), (i, 1), (j, 1)),
                             ((j, -1), (i, 1), (j, 1), (i, -1))):
                    position = list(base)
                    for direction, sign in path:
                        if sign < 0:
                            position[direction] = (position[direction] - 1) % period
                        occurrences[(tuple(position), direction)] += 1
                        if sign > 0:
                            position[direction] = (position[direction] + 1) % period
                    check(tuple(position) == base, 'complete clover leaf closure')
        for direction in range(3):
            incoming = list(origin); incoming[direction] = period - 1
            count = occurrences[(origin, direction)] + occurrences[(tuple(incoming), direction)]
            check(count == 32, 'two-incident full clover occurrence count')
            result.append({'period': period, 'direction': direction, 'occurrences': count})
    return result

def budgets():
    check(3 * 3 * 2 * 35 * 15625 == 9843750, 'metric derivative full row budget')
    check(32 * 3 * sp.Rational(1, 4) == 24, 'all curvature derivative coefficients')
    check(9843750 + 48 == 9843798 < 2 ** 24, 'entire derivative magnetic row')
    check(4 * (2 ** 24) ** 2 == 2 ** 50, 'entire derivative magnetic column')
    check((2 ** 26) ** 2 * 48 < (2 ** 29) ** 2, 'divergence magnetic product budget')
    check(144 * 9 * 2 ** 50 == (36 * 2 ** 25) ** 2, 'full product-rule Cauchy constant')
    check(36 * 2 ** 25 < 2 ** 31, 'coefficient derivative product budget')
    check(2 ** 29 + 2 ** 31 < 2 ** 32, 'entire derivative coefficient budget')
    check(2 ** 47 < (2 ** 26) ** 2, 'connection and creator remainder budget')
    check((2 * 2 ** 27) ** 2 * 48 < (2 ** 31) ** 2, 'both complete multiplication products')
    check(2 ** 32 + 2 ** 31 < 2 ** 33, 'entire signed operator budget')
    check(sp.Rational(2 ** 33, 2) == 2 ** 32, 'signed form half factor')
    check(sp.Rational(2 ** 32, 4) == 2 ** 30, 'prescribed coupling factor')

def digest(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = root / 'signed_electric_magnetic_current_cut_sources.json'
    sources = json.loads(manifest.read_text())
    for record in sources:
        observed = digest(args.source_cache / record['cache_file'])
        for key in ('bytes', 'sha256', 'git_blob'):
            check(observed[key] == record[key], 'immutable source ' + key)
    cs = annihilators()
    for i in range(6):
        for j in range(6):
            zero(cs[i] * cs[j] + cs[j] * cs[i], 'all annihilation CAR')
            zero(cs[i] * cs[j].adjoint() + cs[j].adjoint() * cs[i]
                 - int(i == j) * sp.eye(64), 'all mixed CAR')
    epsilon, gamma0, spatial, planes = native_frame()
    nonzero = coefficient_fixtures(cs, epsilon, gamma0, spatial, planes)
    differentiated = differentiated_fixture(cs, epsilon, gamma0, spatial, planes)
    transported = transported_fixture(cs, epsilon, gamma0, spatial, planes)
    incidence = clover_incidence()
    budgets()
    receipt = {'status': 'PASS', 'scope': 'exact full-Fock operator algebra and constants; no physical Haar quadrature or Ward-sign closure',
               'assertions': sum(CHECKS.values()), 'groups': dict(sorted(CHECKS.items())),
               'canonical_modes': 6, 'fock_states': 64, 'native_outputs': 4,
               'nonzero_gamma_coefficients': nonzero,
               'differentiated_fixture': differentiated,
               'nonzero_separated_coefficients': transported,
               'clover_incidence': incidence, 'source_count': len(sources),
               'proof': digest(root / 'signed_electric_magnetic_current_cut.md'),
               'checker': digest(Path(__file__).resolve()), 'manifest': digest(manifest)}
    args.output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'PASS', 'assertions': receipt['assertions'],
                      'source_count': len(sources), 'output': str(args.output)}))

if __name__ == '__main__':
    main()
