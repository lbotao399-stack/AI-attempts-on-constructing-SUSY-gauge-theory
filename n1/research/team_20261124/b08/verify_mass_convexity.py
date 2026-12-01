"""Finite replay for mass_convexity.md: the thermal Wilson-Majorana partition function in x = 1 + m.

Path-integral side only (no transfer operator is built). One spatial site, N_t time slices,
antiperiodic gluino time, gauge links in a finite subgroup of SU(2) with the Wilson class weight,
temporal gauge with one free temporal link. Every link configuration is summed.

Checked:
  N_t = 1 (binary tetrahedral group) and N_t = 2 (quaternion group): every coefficient of Z(x) is
  nonnegative, although single backgrounds have negative coefficients;
  N_t = 3 (cyclic group of order four): Z is nondecreasing and log Z is convex in log x, through the
  coefficients of Z * theta^2 Z - (theta Z)^2 with theta = x d/dx;
  all cases: 0 <= theta log Z <= 6 V on a grid.
These are finite checks of the executed sums, not a proof.
"""

from itertools import product
from pathlib import Path
import json

import numpy as np

PAULI = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
ZERO = np.zeros((2, 2), complex)
GAMMA = [np.diag([1, 1, -1, -1]).astype(complex)] + [np.block([[ZERO, 1j * s], [-1j * s, ZERO]]) for s in PAULI]
ONE2 = np.eye(2, dtype=complex)


def group(name):
    unit = {"1": ONE2, "i": 1j * PAULI[0], "j": 1j * PAULI[1], "k": 1j * PAULI[2]}
    if name == "Z4":
        elements = [ONE2, -ONE2, unit["k"], -unit["k"]]
    else:
        elements = [sign * unit[a] for a in "1ijk" for sign in (1, -1)]
        if name == "2T":
            for signs in product((1, -1), repeat=4):
                elements.append(0.5 * sum(s * unit[a] for s, a in zip(signs, "1ijk")))
    elements = np.array(elements)
    index = lambda m: int(np.argmin(np.max(np.abs(elements - m), axis=(1, 2))))
    for a in elements:
        for b in elements:
            assert np.max(np.abs(elements[index(a @ b)] - a @ b)) < 1e-12
    mul = np.array([[index(a @ b) for b in elements] for a in elements])
    inv = np.array([index(a.conj().T) for a in elements])
    neg = np.array([index(-a) for a in elements])
    adjoint = np.array([[[0.5 * np.trace(PAULI[a] @ u @ PAULI[b] @ u.conj().T).real for b in range(3)]
                         for a in range(3)] for u in elements])
    half_trace = np.array([0.5 * np.trace(u).real for u in elements])
    reps = np.array([g for g in range(len(elements)) if g < neg[g]])
    return {"mul": mul, "inv": inv, "neg": neg, "ad": adjoint, "half_trace": half_trace, "reps": reps,
            "order": len(elements)}


def pfaffian_polynomials(matrices):
    """Coefficients (highest first) in x = 1 + m of Pf(C D_W(m))/Pf(C) = prod over Kramers pairs (m + lambda)."""
    lam = np.linalg.eigvals(matrices)
    key = np.round(lam.real, 7) * 1e4 + np.round(lam.imag, 7)
    lam = np.take_along_axis(lam, np.argsort(key, axis=1, kind="stable"), axis=1)
    first, second = lam[:, 0::2], lam[:, 1::2]
    assert np.max(np.abs(first - second)) < 1e-6        # Kramers degeneracy of every eigenvalue
    roots = 0.5 * (first + second) - 1.0
    count, half = roots.shape
    coefficients = np.zeros((count, half + 1), complex)
    coefficients[:, 0] = 1
    for j in range(half):
        coefficients[:, 1:] = coefficients[:, 1:] + coefficients[:, :-1] * roots[:, j:j + 1]
    assert np.max(np.abs(coefficients.imag)) < 1e-6 * np.max(np.abs(coefficients.real))
    return coefficients.real


def partition_polynomial(name, n_t, beta, chunk=2048):
    g = group(name)
    mul, inv, neg, reps = g["mul"], g["inv"], g["neg"], g["reps"]
    weight = np.exp(-beta * (1 - g["half_trace"]))
    convolution = weight[mul[inv[:, None], np.arange(g["order"])[None, :]]]
    assert np.min(np.linalg.eigvalsh(convolution)) > -1e-12          # nonnegative character coefficients
    links = 3 * n_t + 1
    lifts = np.array(list(product((0, 1), repeat=links)))
    total = len(reps) ** links
    eye4 = np.eye(4)
    coefficients = np.zeros(6 * n_t + 1)
    most_negative, negative_backgrounds = 0.0, 0
    for start in range(0, total, chunk):
        ids = np.arange(start, min(start + chunk, total))
        digits = np.zeros((len(ids), links), int)
        rest = ids.copy()
        for l in range(links):
            digits[:, l] = reps[rest % len(reps)]
            rest //= len(reps)
        # ---- gauge weight, summed over the sign lifts of every link
        lifted = np.where(lifts[None, :, :] == 1, neg[digits][:, None, :], digits[:, None, :])
        spatial = lifted[:, :, :3 * n_t].reshape(len(ids), len(lifts), n_t, 3)
        temporal = np.zeros((len(ids), len(lifts), n_t), int)            # element 0 is the identity
        temporal[:, :, n_t - 1] = lifted[:, :, 3 * n_t]
        omega = np.ones((len(ids), len(lifts)))
        for t in range(n_t):
            nxt = (t + 1) % n_t
            for i in range(3):
                for j in range(i + 1, 3):
                    a, b = spatial[:, :, t, i], spatial[:, :, t, j]
                    omega *= weight[mul[mul[a, b], mul[inv[a], inv[b]]]]
                a, b, u = temporal[:, :, t], spatial[:, :, nxt, i], spatial[:, :, t, i]
                omega *= weight[mul[mul[a, b], mul[inv[a], inv[u]]]]
        omega = omega.sum(axis=1)
        # ---- Wilson-Majorana matrix at m = 0, antiperiodic in time
        sp = digits[:, :3 * n_t].reshape(len(ids), n_t, 3)
        matrices = np.zeros((len(ids), 12 * n_t, 12 * n_t), complex)
        for t in range(n_t):
            here = slice(12 * t, 12 * t + 12)
            matrices[:, here, here] += 4 * np.eye(12)
            for i in range(3):
                shift = g["ad"][sp[:, t, i]]
                matrices[:, here, here] -= 0.5 * (
                    np.einsum("ab,ncd->nacbd", eye4 - GAMMA[i + 1], shift).reshape(-1, 12, 12)
                    + np.einsum("ab,ndc->nacbd", eye4 + GAMMA[i + 1], shift).reshape(-1, 12, 12))
            nxt = (t + 1) % n_t
            there = slice(12 * nxt, 12 * nxt + 12)
            link = digits[:, 3 * n_t] if t == n_t - 1 else np.zeros(len(ids), int)
            shift = (-1.0 if t == n_t - 1 else 1.0) * g["ad"][link]
            matrices[:, here, there] -= 0.5 * np.einsum("ab,ncd->nacbd", eye4 - GAMMA[0], shift).reshape(-1, 12, 12)
            matrices[:, there, here] -= 0.5 * np.einsum("ab,ndc->nacbd", eye4 + GAMMA[0], shift).reshape(-1, 12, 12)
        poly = pfaffian_polynomials(matrices)
        coefficients += (omega[:, None] * poly).sum(axis=0)
        most_negative = min(most_negative, float(poly.min()))
        negative_backgrounds += int(np.sum(poly.min(axis=1) < -1e-9))
    return coefficients / coefficients[0], total, most_negative, negative_backgrounds


def theta(poly):
    degree = len(poly) - 1
    return poly * np.arange(degree, -1, -1)


def analyse(name, n_t, beta):
    z, total, most_negative, negative_backgrounds = partition_polynomial(name, n_t, beta)
    convexity = np.polysub(np.polymul(z, theta(theta(z))), np.polymul(theta(z), theta(z)))
    xs = np.exp(np.linspace(np.log(1e-3), np.log(1e3), 2001))
    slope = np.polyval(theta(z), xs) / np.polyval(z, xs)
    result = {"group": name, "N_t": n_t, "beta": beta, "adjoint_configurations": total,
              "backgrounds_with_a_negative_coefficient": negative_backgrounds,
              "most_negative_background_coefficient": most_negative,
              "min_coefficient_Z": float(z.min()),
              "min_coefficient_convexity_polynomial": float(convexity.min()),
              "theta_logZ_min": float(slope.min()), "theta_logZ_max": float(slope.max()),
              "coefficients_Z": [float(v) for v in z]}
    assert negative_backgrounds > 0                       # positivity is not fieldwise
    assert -1e-9 < slope.min() and slope.max() < 6 * n_t + 1e-9
    assert convexity.min() > -1e-7 * np.abs(convexity).max()
    if n_t <= 2:
        assert z.min() > -1e-9
    return result


if __name__ == "__main__":
    results = [analyse("2T", 1, 1.3), analyse("Q8", 2, 1.0), analyse("Z4", 3, 1.0)]
    for r in results:
        print(f"{r['group']:>2s}  N_t={r['N_t']}  configurations={r['adjoint_configurations']:7d}  "
              f"backgrounds with a negative coefficient={r['backgrounds_with_a_negative_coefficient']:6d}  "
              f"min coeff Z={r['min_coefficient_Z']:.6g}  min coeff convexity poly={r['min_coefficient_convexity_polynomial']:.6g}  "
              f"theta log Z in [{r['theta_logZ_min']:.4f}, {r['theta_logZ_max']:.4f}] (bound {6 * r['N_t']})")
    Path(__file__).with_name("mass_convexity_verification.json").write_text(json.dumps(results, indent=1) + "\n")
    print("wrote mass_convexity_verification.json")
