"""Check the retained determinant on the donor thermal SU(2) overlap and exact forms."""

from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp


def exact_resolvent_order():
    # A singular noncommuting positive input with nontrivial range in both hard directions.
    a = sp.Matrix([[sp.Rational(1, 2), sp.Rational(1, 8)],
                   [sp.Rational(1, 8), sp.Rational(3, 4)]])
    b = sp.Matrix([[sp.Rational(1, 12), sp.Rational(-1, 18)],
                   [sp.Rational(1, 24), sp.Rational(1, 12)]])
    zero_schur = sp.diag(0, sp.Rational(1, 5))
    upper = zero_schur + b.T * a.inv() * b
    full = upper.row_join(b.T).col_join(b.row_join(a))
    assert full.is_positive_semidefinite and (sp.eye(4) - full).is_positive_definite
    assert full.rank() == 3 and a * b != b * a
    gap = sp.Rational(1, 3)
    assert (a - gap * sp.eye(2)).is_positive_definite
    for level in (1, 2, 3):
        s = sp.Rational(level, 32)
        lam = s / (1 - s)
        exact = upper + lam * sp.eye(2) - b.T * (a + lam * sp.eye(2)).inv() * b
        quadratic = zero_schur + lam * (sp.eye(2) + b.T * a**-2 * b) - lam**2 * b.T * a**-3 * b
        cubic = quadratic + lam**3 * b.T * a**-4 * b
        for difference in (exact - quadratic, cubic - exact,
                           quadratic - (1 - (lam/gap)**2) * exact,
                           (1 + (lam/gap)**3) * exact - cubic):
            assert difference.is_positive_semidefinite
        hard_det = ((1 - s) * a + s * sp.eye(2)).det()
        assert ((1 - s) * full + s * sp.eye(4)).det() == hard_det * ((1 - s) * exact).det()


def positive_logdet(matrix):
    factor = np.linalg.cholesky(matrix)
    return 2 * np.log(factor.diagonal().real).sum()


def check_positive_endpoints(data, singular_values, nullity):
    """Evaluate both endpoints on the original Wilson field and truncate its series."""
    wilson, eigenvectors = np.linalg.eigh(data["H"])
    ratio = 1 - wilson**2 / 49
    polynomial = np.ones(len(wilson))
    term = np.ones(len(wilson))
    order = 1500
    for degree in range(1, order + 1):
        term *= ratio * ((2*degree - 1)/(2*degree))
        polynomial += term
    sign = (eigenvectors * (wilson/7 * polynomial)) @ eigenvectors.conj().T
    finite_dirac = (np.eye(len(wilson)) + data["grading"] @ sign)/2
    epsilon = 49*(97/98)**(order + 1)
    positive = ((finite_dirac + finite_dirac.conj().T)/2 + epsilon*np.eye(len(wilson)))/(1 + 2*epsilon)
    actual = data["overlap"].conj().T @ data["overlap"]
    assert np.linalg.norm(positive - actual, 2) <= 2*epsilon
    squared = singular_values**2
    squared[:nullity] = 0
    fine_logs, local_logs, errors = [], [], []
    kept_identity = np.eye(len(wilson) - 12)
    rho = 1/3
    for mass in (1/8, rho/8):
        fine_log = local_log = error = 0.0
        for level, exponent in ((1, 3), (2, -3), (3, 1)):
            s = level * mass**2
            matrix = (1-s)*positive + s*np.eye(len(wilson))
            hard = matrix[:12, :12]
            cross = matrix[:12, 12:]
            remainder = np.eye(12) - hard
            power = np.eye(12, dtype=complex)
            inverse = power.copy()
            log_polynomial = np.zeros_like(power)
            depth = 16
            for step in range(1, depth + 1):
                power = power @ remainder
                inverse += power
                log_polynomial -= power/step
            retained = matrix[12:, 12:] - cross.conj().T @ inverse @ cross
            assert np.linalg.eigvalsh(retained - s*kept_identity)[0] > -2e-12
            approximate = np.trace(log_polynomial).real + positive_logdet(retained)
            fine = np.log(s + (1-s)*squared).sum()
            alpha = np.linalg.eigvalsh(hard)[0]
            cost = len(wilson)*(2*epsilon + (1-alpha)**(depth+1)/alpha)/s
            assert abs(approximate - fine) < cost + 1e-10
            fine_log += exponent/4*fine
            local_log += exponent/4*approximate
            error += abs(exponent)/4*cost
        fine_logs.append(fine_log)
        local_logs.append(local_log)
        errors.append(error)
    # Express densities in units of the exact G3 at the larger mass.
    fraction = 0 if nullity else np.exp(np.log(singular_values).sum()/2 - fine_logs[0])
    small = np.exp(fine_logs[1] - fine_logs[0])
    assert fraction - 1e-12 <= small <= rho**2 + (1-rho**2)*fraction + 1e-12
    lower = (np.exp(local_logs[1] - errors[1] - fine_logs[0])
             - rho**2 * np.exp(local_logs[0] + errors[0] - fine_logs[0]))/(1-rho**2)
    upper = np.exp(local_logs[1] + errors[1] - fine_logs[0])
    assert max(0, lower) <= fraction + 1e-12 and fraction <= upper + 1e-12
    if nullity:
        assert lower <= 0 and small <= rho**(nullity/2) + 1e-12


def thermal_case(fixture, kind):
    links = fixture["links"]("curved_rational" if kind == "curved" else "flat_holonomy_with_zero_modes")
    if kind == "detuned":
        # Keep the temporal holonomy and change one spatial link.
        links[(0, 0, 0, 0), 0] = fixture["cayley_link"](2, 1/1024)
    assert fixture["plaquette_caps"](links)["adjoint"] < 1/60
    data = fixture["matrices"](links)
    d, charge, grading = (data[key] for key in ("overlap", "C", "grading"))
    # Eliminate precisely one complete fine site. This exercises block algebra on
    # a microscopic torus, below the asymptotic ternary scale of the rank theorem.
    hard = slice(0, 12)
    keep = slice(12, None)
    dirac_hard = d[hard, hard]
    schur = d[keep, keep] - d[keep, hard] @ np.linalg.solve(dirac_hard, d[hard, keep])
    eye = np.eye(len(schur))
    assert np.linalg.norm((2 * schur - eye).conj().T @ (2 * schur - eye) - eye, 2) < 2e-12
    assert np.linalg.norm(schur.conj().T - grading[keep, keep] @ schur @ grading[keep, keep], 2) < 2e-12
    singular_fine = np.linalg.svd(d, compute_uv=False)[::-1]
    singular_keep = np.linalg.svd(schur, compute_uv=False)[::-1]
    expected = 8 if kind == "resonant" else 0
    assert np.count_nonzero(singular_keep < 1e-11) == np.count_nonzero(singular_fine < 1e-11) == expected
    assert np.all(singular_fine[:len(singular_keep)] <= singular_keep + 3e-13)
    if kind == "detuned":
        _, _, vh = np.linalg.svd(d)
        leakage = np.linalg.norm(vh[-8:, hard], 2)**2
        assert leakage < 1/2 and singular_fine[7] < singular_fine[8]/100
        ratio = singular_keep[:8]/singular_fine[:8]
        assert ratio.min() > 1 - 1e-8 and ratio.max() < 1/(1 - 2*leakage) + 1e-8
        def log_cost(values):
            u = np.minimum(values**2, 1)
            v = (1-u)/(64*u)
            return (3*np.log1p(v) + np.log1p(3*v) - 3*np.log1p(2*v)).sum()/4
        fine_cost, small_cost = log_cost(singular_fine), log_cost(singular_keep)
        gamma = (1 - 2*leakage)**12
        assert gamma*(fine_cost - log_cost(singular_fine[8:])) <= small_cost <= fine_cost

    pf = fixture["pfaffian"]
    def normalized_pf(c, op):
        return pf(c @ op) / pf(c)

    factor = normalized_pf(charge[hard, hard], dirac_hard)
    assert abs(factor.imag) < 1e-12 and factor.real > 0
    # An unamputated skew insertion in twelve retained source directions.
    for shift in (0.0, 0.25):
        shifted = d.copy()
        shifted[12:24, 12:24] += shift * np.eye(12)
        small = schur.copy()
        small[:12, :12] += shift * np.eye(12)
        direct = normalized_pf(charge, shifted)
        reduced = factor * normalized_pf(charge[keep, keep], small)
        if shift or kind != "resonant":
            assert direct.real > 0
            assert abs(reduced / direct - 1) < 1e-7
        else:
            assert max(abs(direct), abs(reduced)) < 1e-50
    h = d.conj().T @ d
    a, b = h[hard, hard], h[hard, keep]
    gap = np.linalg.eigvalsh(a)[0]
    s0 = h[keep, keep] - b.conj().T @ np.linalg.solve(a, b)
    ai_b = np.linalg.solve(a, b)
    aii_b = np.linalg.solve(a, ai_b)
    logs = np.zeros(3)
    for level, exponent in ((1, 3), (2, -3), (3, 1)):
        s = level/32
        lam = s/(1 - s)
        exact = h[keep, keep] + lam*eye - b.conj().T @ np.linalg.solve(a + lam*np.eye(len(a)), b)
        quadratic = s0 + lam*(eye + ai_b.conj().T @ ai_b) - lam**2 * ai_b.conj().T @ aii_b
        cubic = quadratic + lam**3 * aii_b.conj().T @ aii_b
        for residual in (exact - quadratic, cubic - exact,
                         quadratic - (1 - (lam/gap)**2)*exact,
                         (1 + (lam/gap)**3)*exact - cubic):
            assert np.linalg.eigvalsh(residual)[0] > -3e-12
        hard_log = positive_logdet((1 - s)*a + s*np.eye(len(a)))
        fine_log = np.log((1 - s)*singular_fine**2 + s).sum()
        assert abs(fine_log - hard_log - positive_logdet((1 - s)*exact)) < 1e-10
        logs += exponent/4 * np.array([hard_log, fine_log, positive_logdet((1 - s)*cubic)])
    massless_hard_log = positive_logdet(a)/4
    hard_cost = len(a)/2*(1/(32*gap))**3
    assert -1e-12 <= logs[0] - massless_hard_log <= hard_cost
    retained_cost = sum(abs(power)/4*len(schur)*((j/(32-j))/gap)**3
                        for j, power in ((1, 3), (2, -3), (3, 1)))
    assert abs(logs[1] - logs[2] - massless_hard_log) <= hard_cost + retained_cost
    check_positive_endpoints(data, singular_fine, expected)
    print(f"{kind}: 192 fine, 180 retained, nullity {expected}; Pfaffians, mass forms and both endpoint brackets passed")


if __name__ == "__main__":
    exact_resolvent_order()
    print("Exact rational singular 4-by-4 form: 12 Loewner inequalities and 3 determinant identities passed")
    fixture = run_path(str(Path(__file__).with_name("verify_overlap.py")))
    for name in ("curved", "resonant", "detuned"):
        thermal_case(fixture, name)
