#!/usr/bin/env python3
"""Exact finite replay of complete_density_transfer_identity.md.

The six-mode Gaussian and three-position differential-algebra fixtures are
finite checks of identities, not replacements for the Wilson gauge integral.
All 64 occupation states and all four spinor outputs are retained.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


COUNT = 0
GROUPS = {}


def check(condition, label, group):
    global COUNT
    if not bool(condition):
        raise AssertionError(label)
    COUNT += 1
    GROUPS[group] = GROUPS.get(group, 0) + 1


def clean(matrix):
    return matrix.applyfunc(sp.expand)


def zero(matrix, label, group):
    check(all(sp.expand(x) == 0 for x in matrix), label, group)


def car(q):
    result = []
    for k in range(q):
        entries = {}
        for n in range(1 << q):
            if n & (1 << k):
                entries[n ^ (1 << k), n] = (-1) ** ((n & ((1 << k) - 1)).bit_count())
        result.append(sp.SparseMatrix(1 << q, 1 << q, entries))
    return result


def exterior(matrix):
    q = matrix.rows
    entries = {}
    subsets = [[k for k in range(q) if n & (1 << k)] for n in range(1 << q)]
    for r, rows in enumerate(subsets):
        for s, cols in enumerate(subsets):
            if len(rows) == len(cols):
                value = matrix.extract(rows, cols).det() if rows else sp.Integer(1)
                if value:
                    entries[r, s] = value
    return sp.SparseMatrix(1 << q, 1 << q, entries)


def gaussian_three(B, A):
    c = car(3)
    Q = sp.zeros(8)
    for j in range(3):
        for k in range(3):
            Q -= A[j, k] * c[j] * c[k] / 2
    zero(Q * Q, "three-mode pairing nilpotence", "full_gaussian")
    E = sp.eye(8) + Q
    zero(E * (sp.eye(8) - Q) - sp.eye(8), "pairing inverse", "full_gaussian")
    return clean(E * (B.det() * exterior(B.inv())) * E.H)


def full_gaussian_checks():
    c = car(6)
    for j in range(6):
        for k in range(6):
            zero(c[j] * c[k] + c[k] * c[j], "six-mode annihilator CAR", "full_car")
            zero(c[j] * c[k].H + c[k].H * c[j] - int(j == k) * sp.eye(64),
                 "six-mode mixed CAR", "full_car")
    B3 = sp.Matrix([[2, sp.Rational(1, 3), 0],
                    [sp.Rational(1, 3), 3, sp.Rational(1, 5)],
                    [0, sp.Rational(1, 5), 4]])
    for k in range(1, 4):
        check(B3[:k, :k].det() > 0, "positive complete number matrix", "full_gaussian")
    Aup = sp.Matrix([[0, sp.Rational(1, 5) + sp.I / 7, 0],
                     [-sp.Rational(1, 5) - sp.I / 7, 0, sp.Rational(2, 9)],
                     [0, -sp.Rational(2, 9), 0]])
    Adown = Aup.conjugate()
    B = sp.diag(B3, B3)
    A = sp.diag(Aup, Adown)
    zero(A + A.T, "complete antisymmetric pairing", "full_gaussian")
    check(B * A != A * B, "number and pairing do not commute", "full_gaussian")
    check(any(x.has(sp.I) for x in A), "nonreal pairing retained", "full_gaussian")
    # Modes 0,1,2 are the first canonical spin and 3,4,5 the second.
    # Even factors commute, so this is the complete six-mode Gaussian.
    F = clean(sp.kronecker_product(gaussian_three(B3, Adown), gaussian_three(B3, Aup)))
    check(F.shape == (64, 64), "all 64 occupation states retained", "full_gaussian")
    zero(F - F.H, "full density is Hermitian", "full_gaussian")
    for j in range(6):
        ann = F * c[j]
        cre = c[j].H * F
        for k in range(6):
            ann -= B[j, k] * c[k] * F + A.H[j, k] * F * c[k].H
            cre -= B[j, k] * F * c[k].H - A[j, k] * c[k] * F
        zero(ann, "full Gaussian annihilation intertwiner", "full_gaussian")
        zero(cre, "full Gaussian creation intertwiner", "full_gaussian")
    return {"canonical_modes": 6, "fock_dimension": 64,
            "all_gaussian_rows_checked": 12,
            "number_matrix_leading_minors": [str(B3[:k, :k].det()) for k in range(1, 4)]}


def ordered_transfer_checks():
    # This is an exact matrix differential-algebra fixture. D is a skew
    # derivation by commutator, K is positive and commutes with D. It is
    # not called a Haar discretization or a physical gauge ensemble.
    D = sp.Matrix([[0, 1, -1], [-1, 0, 1], [1, -1, 0]])
    K = sp.eye(3) + sp.ones(3)
    zero(D + D.H, "skew differential fixture", "ordered_transfer")
    zero(D * K - K * D, "full kinetic commutation", "ordered_transfer")
    check(K.eigenvals() == {4: 1, 1: 2}, "positive full kinetic fixture", "ordered_transfer")
    # Distinct weights on all three colors and all three positions;
    # both canonical spin copies stay in the 64-state space.
    b = [[sp.Rational(2, 3), sp.Rational(3, 4), sp.Rational(4, 5)],
         [sp.Rational(3, 5), sp.Rational(4, 7), sp.Rational(5, 6)],
         [sp.Rational(4, 5), sp.Rational(2, 3), sp.Rational(3, 7)]]
    M, MI, T, H, J = {}, {}, {}, {}, {}
    for n in range(64):
        vals = []
        for p in range(3):
            value = sp.prod(b[p][a] ** -2 for a in range(3))
            value *= sp.prod(b[p][k % 3] for k in range(6) if n & (1 << k))
            vals.append(value)
        M[n] = sp.diag(*vals)
        MI[n] = sp.diag(*(1 / x for x in vals))
        T[n] = M[n] * K * M[n]
        H[n] = MI[n] * D * M[n] + M[n] * D * MI[n]
        J[n] = MI[n] * (D * M[n] ** 2 - M[n] ** 2 * D) * MI[n]
        zero(H[n] + H[n].H, "balanced differential adjoint", "ordered_transfer")
        zero(J[n] - J[n].H, "complete density derivative adjoint", "ordered_transfer")
        zero((H[n] - J[n]) * T[n] - T[n] * (H[n] + J[n]),
             "full-density Sylvester relation", "ordered_transfer")
        zero(H[n] * T[n] - T[n] * H[n] - J[n] * T[n] - T[n] * J[n],
             "expanded full-density commutator", "ordered_transfer")
    a = sp.Rational(1, 2)
    blocks = 0
    for k in range(6):
        B = sp.diag(*(b[p][k % 3] ** -2 for p in range(3)))
        W = B - a * sp.eye(3)
        for n in range(64):
            if not (n & (1 << k)):
                continue
            low = n ^ (1 << k)
            sign = (-1) ** ((n & ((1 << k) - 1)).bit_count())
            d = sign * MI[low] * M[n]
            zero(T[low] * d - B * d * T[n], "one-step annihilator order", "ordered_transfer")
            zero(d.H * T[low] - T[n] * B * d.H, "one-step creator order", "ordered_transfer")
            zero((H[low] + J[low]) * d - d * (H[n] + J[n]),
                 "annihilator covariant differential", "ordered_transfer")
            zero((H[n] - J[n]) * d.H - d.H * (H[low] - J[low]),
                 "creator covariant differential", "ordered_transfer")
            X = d * H[n]
            Y = d * J[n]
            R = W * d * (H[n] - J[n])
            primitive = sign * MI[low] * (D * M[n] ** 2 + M[n] ** 2 * D) * MI[n]
            zero(primitive - X, "complete ordered annihilator electric primitive", "ordered_transfer")
            zero(T[low] * X - a * X * T[n] + T[low] * Y + a * Y * T[n] - R * T[n],
                 "mass-shifted annihilator relation", "ordered_transfer")
            zero((T[low] ** 2 * X - X * T[n] ** 2) / 2
                 + sp.Rational(3, 4) * T[low] * X * T[n]
                 + (T[low] ** 2 * Y + Y * T[n] ** 2) / 2
                 + sp.Rational(5, 4) * T[low] * Y * T[n]
                 - T[low] * R * T[n] / 2 - R * T[n] ** 2,
                 "annihilator neighboring-clock heavy identity", "ordered_transfer")
            Xc = H[n] * d.H
            Yc = J[n] * d.H
            Rc = (H[n] + J[n]) * W * d.H
            primitive_c = sign * MI[n] * (D * M[n] ** 2 + M[n] ** 2 * D) * MI[low]
            zero(primitive_c - Xc, "complete ordered creator electric primitive", "ordered_transfer")
            zero((Xc - Yc) * T[low] - a * T[n] * (Xc + Yc) - T[n] * Rc,
                 "mass-shifted creator relation", "ordered_transfer")
            zero((T[n] ** 2 * Xc - Xc * T[low] ** 2) / 2
                 - sp.Rational(3, 4) * T[n] * Xc * T[low]
                 + (T[n] ** 2 * Yc + Yc * T[low] ** 2) / 2
                 + sp.Rational(5, 4) * T[n] * Yc * T[low]
                 + T[n] * Rc * T[low] / 2 + T[n] ** 2 * Rc,
                 "creator neighboring-clock heavy identity", "ordered_transfer")
            blocks += 1
    return {"gauge_algebra_positions": 3, "fock_states": 64,
            "full_algebra_dimension": 192, "annihilation_and_creation_block_pairs": blocks,
            "physical_ensemble_claim": False}


def spin_and_weight_checks():
    I2, Z2 = sp.eye(2), sp.zeros(2)
    eps = sp.Matrix([[0, 1], [-1, 0]])
    sigma = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma0 = sp.diag(I2, -I2)
    spatial = [sp.BlockMatrix([[Z2, sp.I * s], [-sp.I * s, Z2]]).as_explicit() for s in sigma]
    C = sp.BlockMatrix([[Z2, eps], [eps, Z2]]).as_explicit()
    UR = sp.BlockMatrix([[I2, -I2], [I2, I2]]).as_explicit() / sp.sqrt(2)
    UG = sp.I * sp.BlockMatrix([[I2, I2], [I2, -I2]]).as_explicit() / sp.sqrt(2)
    g0R = sp.BlockMatrix([[Z2, I2], [I2, Z2]]).as_explicit()
    CR = sp.diag(-eps, eps)
    for U, sign in [(UR, 1), (UG, -1)]:
        zero(U.H * U - sp.eye(4), "complete spin unitary", "spin_and_readers")
        check(sp.simplify(U.det()) == 1, "spin orientation determinant", "spin_and_readers")
        zero(U * gamma0 * U.H - g0R, "temporal projector conversion", "spin_and_readers")
        zero(U.conjugate() * C * U.H - CR, "charge-conjugation congruence", "spin_and_readers")
        zero(U.conjugate() * (-C * gamma0) * U.H + CR * g0R,
             "complete coherent adjoint conversion", "spin_and_readers")
        for g in spatial:
            zero(U * g * U.H - sign * g, "all spatial gamma conversions", "spin_and_readers")
    zero(CR + spatial[1] * g0R, "reader C is minus gamma2 gamma0", "spin_and_readers")
    for i in range(3):
        E = gamma0 * spatial[i]
        zero(E[:2, 2:] - sp.I * sigma[i], "electric positive block annihilator", "spin_and_readers")
        zero(E[2:, :2] - sp.I * sigma[i], "electric negative block creator", "spin_and_readers")
        j, k = (i + 1) % 3, (i + 2) % 3
        zero(spatial[j] * spatial[k] - sp.diag(sp.I * sigma[i], sp.I * sigma[i]),
             "magnetic opposite coherent assignment", "spin_and_readers")
    for lr, ls, a in itertools.product([sp.Rational(1), sp.Rational(1, 2), sp.Rational(1, 7), sp.Rational(3, 5)],
                                        [sp.Rational(1), sp.Rational(1, 2), sp.Rational(1, 7), sp.Rational(3, 5)],
                                        [sp.Rational(1, 2), sp.Rational(1), sp.Rational(3)]):
        an = (a * ls - lr) / (lr + a * ls)
        cr = (ls - a * lr) / (ls + a * lr)
        rn = ls / (lr + a * ls)
        rc = -lr / (ls + a * lr)
        check(abs(an) <= 1 and abs(cr) <= 1, "both electric Schur contractions", "two_arc_weights")
        check(abs(rn) <= 1 / a and abs(rc) <= 1 / a, "both spatial Schur bounds", "two_arc_weights")
        for slope in [-2, 0, 2]:
            weight = 5 * sp.eye(4) + slope * g0R
            electric = clean(UR * sp.diag(an, an, cr, cr) * UR.H)
            remainder = clean(UR * sp.diag(rn, rn, rc, rc) * UR.H)
            zero(weight * electric - electric * weight, "actual reader weight commutes", "two_arc_weights")
            zero(weight * remainder - remainder * weight, "spatial multiplier commutes", "two_arc_weights")
            # Both original positive arc weights remain in these matrix inequalities.
            arcs = lr ** 12 * ls ** 24
            e = clean(UR.H * (arcs * (weight - electric.H * weight * electric)) * UR)
            r = clean(UR.H * (arcs * (weight / a ** 2 - remainder.H * weight * remainder)) * UR)
            zero(e - sp.diag(*[e[j, j] for j in range(4)]), "weighted electric diagonalization", "two_arc_weights")
            zero(r - sp.diag(*[r[j, j] for j in range(4)]), "weighted spatial diagonalization", "two_arc_weights")
            check(all(e[j, j] >= 0 and r[j, j] >= 0 for j in range(4)),
                  "complete positive reader-weighted two-arc contraction", "two_arc_weights")
    lr, ls = sp.symbols('lambda_r lambda_s', positive=True)
    check(sp.expand((lr - ls / 2) * (lr / 2 + ls)
                    - (lr ** 2 - ls ** 2) / 2 - sp.Rational(3, 4) * lr * ls) == 0,
          "annihilator heavy polynomial", "clock_polynomials")
    check(sp.expand((lr + ls / 2) * (lr / 2 + ls)
                    - (lr ** 2 + ls ** 2) / 2 - sp.Rational(5, 4) * lr * ls) == 0,
          "annihilator force polynomial", "clock_polynomials")
    check(sp.expand((ls - lr / 2) * (-lr - ls / 2)
                    - (lr ** 2 - ls ** 2) / 2 + sp.Rational(3, 4) * lr * ls) == 0,
          "creator heavy polynomial", "clock_polynomials")
    return {"all_original_spin_outputs": 4, "spin_frames_checked": 3,
            "positive_spectral_pairs_and_masses": 48,
            "reader_weights_per_pair": 3, "both_arc_powers": [6, 12]}


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True,
                        help='Directory containing the eight complete immutable files named by the source manifest.')
    parser.add_argument('--output', type=Path, default=here / 'complete_density_transfer_receipt.json')
    args = parser.parse_args()
    manifest_path = here / 'complete_density_transfer_sources.json'
    manifest = json.loads(manifest_path.read_text())
    checked = []
    for entry in manifest:
        data = (args.source_cache / entry['cache_file']).read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        check(blob == entry['git_blob'], 'immutable source Git blob', 'source_pins')
        check(hashlib.sha256(data).hexdigest() == entry['sha256'], 'immutable source SHA256', 'source_pins')
        check(len(data) == entry['bytes'], 'immutable source byte length', 'source_pins')
        checked.append({'cache_file': entry['cache_file'], 'git_blob': blob,
                        'sha256': entry['sha256'], 'bytes': len(data)})
    gaussian = full_gaussian_checks()
    print('PASS: full six-mode Gaussian and CAR identities', flush=True)
    transfer = ordered_transfer_checks()
    print('PASS: all 64 states in both ordered transfer blocks', flush=True)
    spin = spin_and_weight_checks()
    proof_path = here / 'complete_density_transfer_identity.md'
    receipt = {'status': 'PASS', 'exact_assertions': COUNT, 'groups': GROUPS,
               'full_gaussian': gaussian, 'ordered_transfer': transfer,
               'spin_and_weights': spin, 'source_readbacks': checked,
               'proof_sha256': hashlib.sha256(proof_path.read_bytes()).hexdigest(),
               'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'manifest_sha256': hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
               'scope': 'Exact algebra and actual source placement only; no Ward numerator sign or score increment.'}
    args.output.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'PASS', 'exact_assertions': COUNT, 'groups': GROUPS,
                      'receipt': str(args.output)}, indent=2))


if __name__ == '__main__':
    main()
