#!/usr/bin/env python3
"""Independent complete finite-lattice overlap diagnostics and exact algebra.

Human operator: Li Botao. AI author: GPT-6 Astra Pro /root/overlap_verifier.
This program does not certify continuum estimates, reflection positivity,
index divisibility by four, or any construction-score gate.

The four donor gamma matrices, grading and spinJ are copied literally from
YM/CF/Lattice/Cliff.lean at 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
C=spinJ^{-1} grading; no Weyl projection is used. The action matrix is C D_m,
D_m=m I+(1-m)overlap, overlap=(I+grading sign(H))/2. All spectral arithmetic
below is floating point and is explicitly distinguished from SymPy checks.
"""

import os

# Dense matrices are small; reproducible one-thread BLAS avoids oversubscription.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import hashlib
import itertools
import json
import platform
from pathlib import Path

import numpy as np
import sympy as sp


DONOR = "986dd35e0c0c930b90b0cd5886fb066ff7126be0"
INPUT_MAIN = "496b64b7c802cf87e13431a8b22630ea45a352a2"
TOLERANCE = 2e-10


def spin_matrices():
    i = sp.I
    gamma = [
        sp.Matrix([[0, 0, 0, -i], [0, 0, -i, 0], [0, i, 0, 0], [i, 0, 0, 0]]),
        sp.Matrix([[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]]),
        sp.Matrix([[0, 0, -i, 0], [0, 0, 0, i], [i, 0, 0, 0], [0, -i, 0, 0]]),
        sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
    ]
    grading = sp.diag(1, 1, -1, -1)
    spinj = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
    return gamma, grading, spinj


def symbolic_pfaffian(a):
    if a.rows == 0:
        return sp.Integer(1)
    total = 0
    for j in range(1, a.rows):
        keep = [k for k in range(a.rows) if k not in (0, j)]
        total += (-1) ** (j + 1) * a[0, j] * symbolic_pfaffian(a.extract(keep, keep))
    return sp.expand(total)


def pfaffian(a):
    """Pivoted skew Gaussian elimination; this never takes a determinant root."""
    a = np.array(a, dtype=complex, copy=True)
    n = a.shape[0]
    assert n % 2 == 0 and a.shape == (n, n)
    result = 1.0 + 0.0j
    for k in range(0, n - 1, 2):
        p = k + 1 + int(np.argmax(np.abs(a[k, k + 1 :])))
        if abs(a[k, p]) < 1e-28:
            return 0.0 + 0.0j
        if p != k + 1:
            a[[k + 1, p], :] = a[[p, k + 1], :]
            a[:, [k + 1, p]] = a[:, [p, k + 1]]
            result *= -1
        pivot = a[k, k + 1]
        result *= pivot
        if k + 2 < n:
            b, c = a[k, k + 2 :].copy(), a[k + 1, k + 2 :].copy()
            a[k + 2 :, k + 2 :] += (np.outer(c, b) - np.outer(b, c)) / pivot
    return result


def exact_checks():
    checks = []

    def check(name, condition):
        assert condition, name
        checks.append(name)

    gamma, grading, spinj = spin_matrices()
    c = spinj.inv() * grading
    for mu in range(4):
        check(f"gamma_{mu + 1}_Hermitian", gamma[mu].H == gamma[mu])
        check(f"gamma_{mu + 1}_spinJ", gamma[mu] * spinj == spinj * sp.conjugate(gamma[mu]))
        check(f"gamma_{mu + 1}_charge", gamma[mu].T * c == -c * gamma[mu])
        for nu in range(mu, 4):
            check(f"Clifford_{mu + 1}_{nu + 1}", gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == 2 * int(mu == nu) * sp.eye(4))
    check("grading_product", gamma[0] * gamma[1] * gamma[2] * gamma[3] == grading)
    check("spinJ_square", spinj * spinj == -sp.eye(4))
    check("C_skew", c.T == -c)
    check("C_unitary", c.H * c == sp.eye(4))
    check("C_site_color_Pfaffian", symbolic_pfaffian(sp.kronecker_product(c, sp.eye(3))) == -1)

    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    for axis in range(3):
        t = sp.Rational(axis + 1, 20000)
        u = (1 - t * t) / (1 + t * t) * sp.eye(2) + 2 * sp.I * t / (1 + t * t) * pauli[axis]
        r = sp.Matrix(3, 3, lambda a, b: sp.simplify(sp.trace(pauli[a] * u * pauli[b] * u.H) / 2))
        check(f"rational_SU2_axis_{axis}_unitary", (u.H * u).applyfunc(sp.simplify) == sp.eye(2))
        check(f"rational_SU2_axis_{axis}_det", sp.simplify(u.det()) == 1)
        check(f"rational_Ad_axis_{axis}_real", r == sp.conjugate(r))
        check(f"rational_Ad_axis_{axis}_orthogonal", r.T * r == sp.eye(3))
        check(f"rational_Ad_axis_{axis}_det", r.det() == 1)
    check("rational_full_field_plaquette_bound", sp.Rational(8 * 7, 20000) < sp.Rational(1, 120))

    # This four-mode matrix is a diagnostic, not an actual topological lattice.
    # It distinguishes even index from index divisible by four, and preserves
    # the saturated source coefficient when its vacuum Pfaffian vanishes.
    d0 = sp.diag(0, 0, 1, 1)
    m = sp.Symbol("m", real=True)
    dm = m * sp.eye(4) + (1 - m) * d0
    a = c * dm
    check("four_mode_GW", grading * d0 + d0 * grading == 2 * d0 * grading * d0)
    check("four_mode_reality", d0 * spinj == spinj * sp.conjugate(d0))
    check("four_mode_index_two", sp.trace(grading * (sp.eye(4) - d0)) == 2)
    check("four_mode_Z4_Jacobian_minus_one", sp.exp(-sp.I * sp.pi * 2 / 2) == -1)
    check("four_mode_vacuum_m", symbolic_pfaffian(a) / symbolic_pfaffian(c) == m)
    check("four_mode_saturated_source_nonzero", a[2, 3] / symbolic_pfaffian(c) == -1)
    rotation = sp.Matrix([[0, 1], [-1, 0]])
    charged_temporal = sp.BlockMatrix([[sp.zeros(2), rotation], [-rotation, sp.zeros(2)]]).as_explicit()
    kernel_time_color = sp.BlockMatrix([[sp.eye(2)], [-rotation]]).as_explicit()
    check("actual_holonomy_charged_temporal_square", charged_temporal ** 2 == sp.eye(4))
    check("actual_holonomy_charged_zero_basis", charged_temporal * kernel_time_color == kernel_time_color)
    check("actual_holonomy_eight_kernel_orientation", symbolic_pfaffian(sp.kronecker_product(c, sp.eye(2))) == 1)
    check("actual_holonomy_full_mode_count", 8 + 120 + 64 == DIMENSION)
    # Eight-mode rational GW algebra tests the noncommuting massive axial
    # ordering and the qualification that the symmetric generator is not an
    # involution. This is algebraic input testing, not an actual gauge field.
    d8 = sp.Rational(9, 25) * sp.eye(8) + sp.Rational(12, 25) * sp.kronecker_product(gamma[3], rotation)
    chir8 = sp.kronecker_product(grading, sp.eye(2))
    c8 = sp.kronecker_product(c, sp.eye(2))
    j8 = sp.kronecker_product(spinj, sp.eye(2))
    k8 = chir8 * (sp.eye(8) - d8)
    a8 = c8 * (m * sp.eye(8) + (1 - m) * d8)
    check("eight_mode_rational_GW", chir8 * d8 + d8 * chir8 == 2 * d8 * chir8 * d8)
    check("eight_mode_rational_reality", d8 * j8 == j8 * sp.conjugate(d8))
    check("eight_mode_rational_massless_axial", k8.T * c8 * d8 + c8 * d8 * k8 == sp.zeros(8))
    check("eight_mode_rational_massive_axial_order", (k8.T * a8 + a8 * k8 - 2 * m * c8 * (sp.eye(8) - d8) * chir8 * (sp.eye(8) - d8)).applyfunc(sp.expand) == sp.zeros(8))
    check("eight_mode_generator_square", k8 ** 2 == sp.Rational(16, 25) * sp.eye(8))
    check("eight_mode_Pfaffian_polynomial", sp.expand(symbolic_pfaffian(a8) - (m ** 2 + (1 - m ** 2) * sp.Rational(9, 25)) ** 2) == 0)
    checks_for_pf = sp.Matrix([[0, 2, 3, 5], [-2, 0, 7, 11], [-3, -7, 0, 13], [-5, -11, -13, 0]])
    check("Pfaffian_elimination_against_exact", abs(pfaffian(np.array(checks_for_pf, complex)) - complex(symbolic_pfaffian(checks_for_pf))) < 1e-13)
    return {"symbolic_count": len(checks) - 1, "floating_algorithm_cross_checks": 1, "checks": checks, "scope": "Exact SymPy identities except the explicitly named elimination cross-check.", "four_mode_saturated_source": "vacuum=m; normalized coefficient of lambda_1 lambda_2 is -1 at every m; index=2"}


PAULI = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]], complex), np.diag([1, -1]).astype(complex)]
SITES = list(itertools.product(range(2), repeat=4))
SITE_INDEX = {x: k for k, x in enumerate(SITES)}
VOLUME = len(SITES)
DIMENSION = 12 * VOLUME


def cayley_link(axis, t):
    return (1 - t * t) / (1 + t * t) * np.eye(2) + 2j * t / (1 + t * t) * PAULI[axis]


def adjoint(u):
    r = np.array([[np.trace(PAULI[a] @ u @ PAULI[b] @ u.conj().T) / 2 for b in range(3)] for a in range(3)])
    assert np.max(np.abs(r.imag)) < 1e-13
    return r.real


def neighbor(x, mu):
    y = list(x)
    y[mu] = (y[mu] + 1) % 2
    return tuple(y)


def links(kind):
    result = {}
    for x in SITES:
        for mu in range(4):
            if kind == "free":
                u = np.eye(2, dtype=complex)
            elif kind == "curved_rational":
                integer = 1 + (3 * SITE_INDEX[x] + 5 * mu) % 7
                signed = (-1) ** (sum(x) + mu) * integer / 20000
                u = cayley_link((SITE_INDEX[x] + 2 * mu) % 3, signed)
            elif kind == "flat_holonomy_with_zero_modes":
                u = (np.eye(2) + 1j * PAULI[2]) / np.sqrt(2) if mu == 3 else np.eye(2, dtype=complex)
            else:
                raise ValueError(kind)
            result[x, mu] = u
    return result


def plaquette_caps(field):
    fundamental, ad = 0.0, 0.0
    for x in SITES:
        for mu in range(4):
            for nu in range(mu + 1, 4):
                p = field[x, mu] @ field[neighbor(x, mu), nu] @ field[neighbor(x, nu), mu].conj().T @ field[x, nu].conj().T
                fundamental = max(fundamental, float(np.linalg.norm(p - np.eye(2), 2)))
                ad = max(ad, float(np.linalg.norm(adjoint(p) - np.eye(3), 2)))
    return {"fundamental": fundamental, "adjoint": ad}


def matrices(field):
    gamma, grading, spinj = spin_matrices()
    gamma = [np.kron(np.eye(VOLUME), np.kron(np.array(g, complex), np.eye(3))) for g in gamma]
    grading = np.kron(np.eye(VOLUME), np.kron(np.array(grading, complex), np.eye(3)))
    spinj = np.kron(np.eye(VOLUME), np.kron(np.array(spinj, complex), np.eye(3)))
    h0 = -np.eye(DIMENSION, dtype=complex)
    for mu in range(4):
        shift = np.zeros((DIMENSION, DIMENSION), complex)
        for x in SITES:
            row, col = 12 * SITE_INDEX[x], 12 * SITE_INDEX[neighbor(x, mu)]
            seam = -1 if mu == 3 and x[3] == 1 else 1
            shift[row : row + 12, col : col + 12] = seam * np.kron(np.eye(4), adjoint(field[x, mu]))
        h0 += np.eye(DIMENSION) - (shift + shift.conj().T) / 2 + gamma[mu] @ (shift - shift.conj().T) / 2
    h = grading @ h0
    assert np.max(np.abs(h - h.conj().T)) < 1e-13
    eigenvalues, eigenvectors = np.linalg.eigh(h)
    assert np.min(np.abs(eigenvalues)) > 0.7
    polarity = (eigenvectors * np.sign(eigenvalues)) @ eigenvectors.conj().T
    d = (np.eye(DIMENSION) + grading @ polarity) / 2
    return {"H": h, "overlap": d, "grading": grading, "J": spinj, "C": -spinj @ grading, "H_eigenvalues": eigenvalues}


def max_entry(a):
    return float(np.max(np.abs(a)))


def exact_neutral_pfaffian(mass):
    """The exact symbolic polynomial proved in flat_holonomy.md."""
    return sp.prod((mass ** 2 + (1 - mass ** 2) * (1 + 2 * k / sp.sqrt(4 * k * k + 1)) / 2) ** (2 * sp.binomial(3, k)) for k in range(4))


def matrix_diagnostics(kind):
    field = links(kind)
    matrix = matrices(field)
    d, grading, j, c = [matrix[k] for k in ("overlap", "grading", "J", "C")]
    identity = np.eye(DIMENSION)
    k = grading @ (identity - d)
    errors = {
        "GW": max_entry(grading @ d + d @ grading - 2 * d @ grading @ d),
        "gamma5_Hermiticity": max_entry(d.conj().T - grading @ d @ grading),
        "real_structure": max_entry(d @ j - j @ d.conjugate()),
        "charge_transpose": max_entry(d.T @ c - c @ d),
        "Majorana_skew": max_entry((c @ d).T + c @ d),
        "axial_action_invariance": max_entry(k.T @ c @ d + c @ d @ k),
        "normality": max_entry(d @ d.conj().T - d.conj().T @ d),
    }
    caps = plaquette_caps(field)
    assert caps["fundamental"] < 1 / 120
    assert caps["adjoint"] < 1 / 60
    assert all(v < TOLERANCE for v in errors.values()), errors
    singular_values = np.linalg.svd(d, compute_uv=False)
    nullity = int(np.count_nonzero(singular_values < 1e-11))
    if kind == "flat_holonomy_with_zero_modes":
        assert nullity == 8
    else:
        assert nullity == 0
    mass_rows = []
    c_pf = pfaffian(c)
    assert abs(c_pf - 1) < 1e-12
    for mass in (0.0, 1 / 16, 1 / 4, 1.0):
        dm = mass * identity + (1 - mass) * d
        a = c @ dm
        direct_pf = pfaffian(a) / c_pf
        sv = np.linalg.svd(dm, compute_uv=False)
        hermitian_part_min = float(np.linalg.eigvalsh((dm + dm.conj().T) / 2)[0])
        defect = max_entry(k.T @ a + a @ k - 2 * mass * c @ (identity - d) @ grading @ (identity - d))
        assert defect < TOLERANCE
        assert hermitian_part_min >= mass - TOLERANCE
        assert float(sv[-1]) >= mass - TOLERANCE
        assert abs(direct_pf.imag) < TOLERANCE * max(abs(direct_pf.real), 1e-100)
        if mass > 0 or nullity == 0:
            assert direct_pf.real > 0
            sign, log_det = np.linalg.slogdet(dm)
            pf_det_log_error = abs(2 * np.log(direct_pf.real) - log_det)
            assert pf_det_log_error < 1e-8
            assert abs(sign - 1) < TOLERANCE
            if mass > 0:
                assert np.log(direct_pf.real) >= DIMENSION / 2 * np.log(mass) - TOLERANCE
        else:
            assert abs(direct_pf) < 1e-24
            pf_det_log_error = None
        mass_rows.append({"m": mass, "oriented_direct_Pfaffian_real": float(direct_pf.real), "oriented_direct_Pfaffian_imag": float(direct_pf.imag), "smallest_singular_value": float(sv[-1]), "Hermitian_part_minimum": hermitian_part_min, "massive_axial_defect_error": defect, "Pfaffian_square_vs_determinant_log_error": pf_det_log_error})
        if kind in ("free", "flat_holonomy_with_zero_modes"):
            exact_mass = sp.Rational(mass)
            neutral = exact_neutral_pfaffian(exact_mass)
            exact_pf = neutral ** 3 if kind == "free" else exact_mass ** 4 * neutral
            formula_error = abs(direct_pf - float(exact_pf))
            assert formula_error < TOLERANCE
            mass_rows[-1]["exact_spectral_formula_float_error"] = float(formula_error)
    result = {"background": kind, "dimension": DIMENSION, "sites": VOLUME, "spin_components": 4, "adjoint_colors": 3, "plaquette_caps": caps, "H_squared_minimum": float(np.min(matrix["H_eigenvalues"] ** 2)), "H_norm": float(np.max(np.abs(matrix["H_eigenvalues"]))), "identity_errors": errors, "overlap_nullity_at_threshold_1e-11": nullity, "index_trace": {"real": float(np.trace(k).real), "imag": float(np.trace(k).imag)}, "mass_continuations": mass_rows}
    if kind == "curved_rational":
        # Large local gauge transformations preserve plaquette admissibility;
        # no gauge fixing or field projection is used.
        gauge = {x: cayley_link((SITE_INDEX[x] + 1) % 3, (1 + SITE_INDEX[x]) / 23) for x in SITES}
        transformed = {(x, mu): gauge[x] @ field[x, mu] @ gauge[neighbor(x, mu)].conj().T for x in SITES for mu in range(4)}
        transformed_matrix = matrices(transformed)
        g = np.zeros((DIMENSION, DIMENSION))
        for x in SITES:
            row = 12 * SITE_INDEX[x]
            g[row : row + 12, row : row + 12] = np.kron(np.eye(4), adjoint(gauge[x]))
        gauge_errors = {"H_covariance": max_entry(transformed_matrix["H"] - g @ matrix["H"] @ g.T), "overlap_covariance": max_entry(transformed_matrix["overlap"] - g @ d @ g.T), "Pfaffian_invariance": abs(pfaffian(c @ transformed_matrix["overlap"]) / pfaffian(c @ d) - 1)}
        assert all(value < TOLERANCE for value in gauge_errors.values())
        result["gauge_covariance_errors"] = {name: float(value) for name, value in gauge_errors.items()}
    if kind == "flat_holonomy_with_zero_modes":
        # Eight real orthonormal kernel vectors are physical source smearings.
        # The physical matrix remains 192-dimensional; the bordered matrix
        # evaluates the full eight-insertion coefficient without dividing by Pf.
        sources = np.zeros((DIMENSION, 8))
        rotation = adjoint(field[SITES[0], 3])
        for spin in range(4):
            for color in range(2):
                for x in SITES:
                    v = np.eye(3)[:, color]
                    if x[3] == 1:
                        v = -rotation @ v
                    row = 12 * SITE_INDEX[x] + 3 * spin
                    sources[row : row + 3, 2 * spin + color] = v / 4
        source_errors = {"kernel": max_entry(d @ sources), "orthonormality": max_entry(sources.T @ sources - np.eye(8))}
        assert all(value < TOLERANCE for value in source_errors.values())
        bordered = np.block([[c @ d, sources], [-sources.T, np.zeros((8, 8))]])
        saturated = pfaffian(bordered) / c_pf
        assert abs(saturated.real) > 1e-10
        assert abs(saturated.imag) < TOLERANCE * abs(saturated.real)
        exact_saturated = exact_neutral_pfaffian(sp.Integer(0))
        formula_error = abs(saturated - float(exact_saturated))
        assert formula_error < TOLERANCE
        result["full_bordered_source_saturation"] = {"bordered_dimension": DIMENSION + 8, "ordered_source_count": 8, "coefficient_real": float(saturated.real), "coefficient_imag": float(saturated.imag), "exact_coefficient": str(exact_saturated), "exact_formula_float_error": float(formula_error), "errors": source_errors, "orientation_note": "Eight ordered source forms: the bordered-Pfaffian insertion sign is (-1)^(8*7/2)=1."}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the JSON receipt to this exact path.")
    args = parser.parse_args()
    receipt = {
        "status": "passed",
        "author": "GPT-6 Astra Pro /root/overlap_verifier",
        "human_operator": "Li Botao",
        "input_main_commit": INPUT_MAIN,
        "donor_commit": DONOR,
        "spin_source": "YM/CF/Lattice/Cliff.lean",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "versions": {"python": platform.python_version(), "numpy": np.__version__, "sympy": sp.__version__},
        "arithmetic_scope": "Symbolic rational checks and floating-point complete finite-lattice diagnostics are reported separately. No numerical diagnostic is an analytic uniform theorem.",
        "float_entry_tolerance": TOLERANCE,
        "boundary_conditions": "Spatial periodic; temporal antiperiodic at direction 4 seam only.",
        "order": "Lexicographic site, then donor spin, then adjoint color.",
        "source_orientation": "C=spinJ^{-1} grading=-spinJ grading; divide every raw Pfaffian/source coefficient by Pf(C), a fixed sign.",
        "exact_algebra": exact_checks(),
        "complete_lattice_diagnostics": [matrix_diagnostics(kind) for kind in ("free", "curved_rational", "flat_holonomy_with_zero_modes")],
        "excluded_claims": ["interacting reflection positivity", "continuum or thermodynamic construction", "uniform normalized source bounds", "index divisible by four for every admitted field", "supersymmetry restoration", "scientific score increase"],
    }
    encoded = json.dumps(receipt, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(encoded)
    print(encoded)


if __name__ == "__main__":
    main()
