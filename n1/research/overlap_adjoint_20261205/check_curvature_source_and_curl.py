"""Finite replays of the projected curl chart and the local Majorana mass identity."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

import numpy as np


def shifted(site, axis):
    result = list(site)
    result[axis] += 1
    return tuple(result)


def box_incidence(shape):
    sites = list(product(*(range(side) for side in shape)))
    axes = range(len(shape))
    edges = [(x, i) for x in sites for i in axes if x[i]+1 < shape[i]]
    # The increasing-coordinate tree uses an i-edge when all later coordinates vanish.
    free = [edge for edge in edges if any(edge[0][edge[1]+1:])]
    faces = [(x, i, j) for x in sites for i, j in combinations(axes, 2)
             if x[i]+1 < shape[i] and x[j]+1 < shape[j]]
    edge_index = {e: n for n, e in enumerate(free)}
    face_index = {face: n for n, face in enumerate(faces)}
    curl = np.zeros((len(faces), len(free)), dtype=int)
    inverse = np.zeros((len(free), len(faces)), dtype=int)
    words = []
    for n, (x, i, j) in enumerate(faces):
        word = []
        for edge, sign in (((x, i), 1), ((shifted(x, i), j), 1),
                           ((shifted(x, j), i), -1), ((x, j), -1)):
            if edge in edge_index:
                m = edge_index[edge]
                curl[n, m] += sign
                word.append((m, sign))
        words.append(word)
    for n, (x, i) in enumerate(free):
        for j in range(i+1, len(shape)):
            for step in range(x[j]):
                corner = x[:j] + (step,) + (0,)*(len(shape)-j-1)
                inverse[n, face_index[corner, i, j]] = -1
    np.testing.assert_array_equal(inverse @ curl, np.eye(len(free), dtype=int))
    assert abs(inverse).sum(axis=1).max() <= sum(shape)
    assert abs(inverse).sum(axis=0).max() <= max(shape)**(len(shape)-1)
    return curl, words


def projected_curl_test(rng, frames):
    for shape in ((2, 2), (2, 3, 2, 2), (3, 3, 4, 2)):
        box_incidence(shape)
    curl, words = box_incidence((2, 2, 2, 2))
    inverse = np.linalg.pinv(curl)
    logs = rng.normal(size=(len(curl.T), 3)) * 0.0008

    def plaquette_logs(values):
        angles = np.linalg.norm(values, axis=1)
        pauli_components = np.einsum("ei,ijk->ejk", values, frames["PAULI"])
        links = (np.cos(angles)[:, None, None]*np.eye(2)
                 + 1j*np.sinc(angles/np.pi)[:, None, None]*pauli_components)
        result = []
        for word in words:
            face = frames["IDENTITY"]
            for edge, sign in word:
                face = face @ (links[edge] if sign > 0 else links[edge].conj().T)
            axis, angle = frames["axis_angle"](face)
            result.append(axis*angle)
        return np.array(result)

    def chart(values):
        return inverse @ plaquette_logs(values)

    jacobian = []
    at_zero = []
    for direction in np.eye(logs.size).reshape(-1, *logs.shape):
        step = 1e-6 * direction
        jacobian.append(((chart(logs+step) - chart(logs-step))/(2e-6)).ravel())
        at_zero.append(((chart(step) - chart(-step))/(2e-6)).ravel())
    jacobian = np.array(jacobian).T
    np.testing.assert_allclose(at_zero, np.eye(logs.size), atol=2e-11)
    error = np.linalg.svd(jacobian-np.eye(logs.size), compute_uv=False)
    # The segment from the identity stays invertible when the norm error is < 1.
    logdet = np.log(np.linalg.svd(jacobian, compute_uv=False)).sum()
    assert error[0] < 0.5 and np.isfinite(logdet) and abs(logdet) <= 2*sum(error)
    curvature = plaquette_logs(logs)
    linear_image = curl @ chart(logs)
    remainder = curvature-linear_image
    assert np.linalg.norm(remainder) > 1e-8
    np.testing.assert_allclose(np.vdot(curvature, curvature),
                               np.vdot(linear_image, linear_image)+np.vdot(remainder, remainder))
    print("Four tree inverses and 51 non-Abelian chart derivatives passed")


def positive_root(matrix, inverse=False):
    values, vectors = np.linalg.eigh(matrix)
    assert min(values) > 0
    powers = values**(-0.5 if inverse else 0.5)
    return (vectors*powers) @ vectors.conj().T


def kinetic_and_mass_test(fixture):
    for kind in ("curved_rational", "flat_holonomy_with_zero_modes"):
        component = fixture["matrices"](fixture["links"](kind))
        charge = component["C"]
        operator = component["overlap"]
        identity = np.eye(len(operator))
        # Pin a temporal slice. The transported charged zero modes meet this slice.
        strength = np.repeat([0.7 if x[3] == 0 else 0. for x in fixture["SITES"]], 12)
        rows = np.diag(strength)
        lifted = operator + rows@rows
        metric = np.diag(np.sqrt(1+strength**2))
        local_mass = np.diag(strength**2/(1+strength**2))
        residual = metric @ (identity-rows@np.linalg.solve(lifted, rows)) @ metric
        np.testing.assert_allclose(residual+residual.conj().T,
                                   2*residual.conj().T@residual, atol=2e-12)
        nullity = np.count_nonzero(np.linalg.svd(operator, compute_uv=False) < 1e-10)
        expected_nullity = 8 if kind == "flat_holonomy_with_zero_modes" else 0
        assert nullity == expected_nullity
        assert np.count_nonzero(np.linalg.svd(residual, compute_uv=False) < 1e-10) == nullity
        # Use signed Pfaffians from the physical skew matrices, not determinant magnitudes.
        def logpf(matrix):
            pf = fixture["pfaffian"](charge @ matrix) / fixture["pfaffian"](charge)
            assert pf.real > 0 and abs(pf.imag) < 1e-8*pf.real
            return np.log(pf.real)
        high_log = logpf(lifted) - np.log(np.diagonal(metric)).sum()
        for mass in (0.04, np.sqrt(2)*0.04, np.sqrt(3)*0.04):
            root = positive_root(identity-mass*local_mass)
            fine = mass*local_mass + root@operator@root
            comparison = mass*identity + (1-mass)*residual
            np.testing.assert_allclose(logpf(fine), high_log+logpf(comparison), atol=1e-10)

        wilson = component["grading"]@component["H"]
        laplacian = identity + (wilson+wilson.conj().T)/2
        if nullity == 0:
            square_inverse = positive_root(laplacian, inverse=True)
            kinetic = charge@operator@square_inverse
            singular = np.linalg.svd(kinetic, compute_uv=False)
            original = np.linalg.svd(operator, compute_uv=False)
            cap = 0.2
            left = (np.log(np.linalg.eigvalsh(laplacian)).sum()/4
                    + np.log(np.maximum(cap, singular)).sum()/2)
            upper = np.log(np.maximum(cap*np.sqrt(8), original)).sum()/2
            assert np.log(original).sum()/2-1e-9 <= left <= upper+1e-9
    print("Six signed source-mass identities, zero-mode multiplicities 0 and 8, and cap bound passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    directory = Path(__file__).resolve().parent
    projected_curl_test(np.random.default_rng(305),
                        run_path(str(directory/"check_physical_grid_frames.py")))
    kinetic_and_mass_test(run_path(str(directory/"verify_overlap.py")))
