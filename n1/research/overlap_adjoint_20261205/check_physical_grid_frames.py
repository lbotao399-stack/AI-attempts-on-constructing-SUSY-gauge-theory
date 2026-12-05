"""Finite checks of terminal transport, frame moments and adjoint curvature forms."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

import numpy as np


PAULI = np.array([
    [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]],
])
IDENTITY = np.eye(2, dtype=complex)


def rotation(axis, angle):
    axis = np.asarray(axis) / np.linalg.norm(axis)
    return np.cos(angle) * IDENTITY + 1j * np.sin(angle) * np.einsum("i,ijk->jk", axis, PAULI)


def random_link(rng):
    quaternion = rng.normal(size=4)
    quaternion /= np.linalg.norm(quaternion)
    return quaternion[0] * IDENTITY + 1j * np.einsum("i,ijk->jk", quaternion[1:], PAULI)


def axis_angle(link):
    vector = np.einsum("aij,ji->a", PAULI, link).imag / 2
    sine = np.linalg.norm(vector)
    angle = np.arctan2(sine, np.trace(link).real / 2)
    if sine < 1e-14:
        return np.array([1, 0, 0]), angle
    return vector / sine, angle


def prefixes(links):
    result = [IDENTITY]
    for link in links:
        result.append(result[-1] @ link)
    return result


def close(actual, expected, tol=3e-12):
    np.testing.assert_allclose(actual, expected, atol=tol, rtol=tol)


def check_terminal_transport(rng):
    base = [[random_link(rng) for _ in range(9)] for _ in range(4)]
    original_products = [prefixes(line)[-1] for line in base]
    for prescribed in (prefixes(original_products)[-1], random_link(rng)):
        reference = original_products.copy()
        reference[-1] = prefixes(reference[:-1])[-1].conj().T @ prescribed
        frames = [IDENTITY, *(random_link(rng) for _ in range(3)), IDENTITY]
        target = [frames[i] @ value @ frames[i+1].conj().T for i, value in enumerate(reference)]
        observed = []
        for line, endpoint in zip(base, target):
            width = 6
            initial = prefixes(line[:-width])[-1]
            stored = prefixes(line[-width:])
            axis, angle = axis_angle(initial.conj().T @ endpoint @ stored[-1].conj().T)
            changed = [rotation(axis, j*angle/width) @ prefix for j, prefix in enumerate(stored)]
            links = [left.conj().T @ right for left, right in zip(changed, changed[1:])]
            for j, link in enumerate(links):
                close(axis_angle(link @ line[j-width].conj().T)[1], angle/width)
            recovered = [rotation(axis, -j*angle/width) @ prefix
                         for j, prefix in enumerate(prefixes(links))]
            close(recovered, stored)
            observed.append(prefixes(line[:-width] + links)[-1])
        close(observed, target)
        close(prefixes(observed)[-1], prescribed)
    axis, angle = axis_angle(-IDENTITY)
    close(rotation(axis, angle/6) @ rotation(axis, 5*angle/6), -IDENTITY)
    print("Noncommuting suffix inverses, original and changed terminal products, and central cut passed")


def check_period_three():
    side = 3
    profile = np.array([1., 0., -1.])[np.indices((side,)*4).sum(axis=0) % side]
    shifts = np.arange(4)
    step = 0.037
    angles = step * profile[..., None] * shifts

    def energy(field):
        total = 0.
        for i, j in combinations(range(4), 2):
            face = (field[..., i] + np.roll(field[..., j], -1, axis=i)
                    - np.roll(field[..., i], -1, axis=j) - field[..., j])
            total += np.sum(2*np.sin(face/2)**2)
        return total

    gaps = [j-i for i, j in combinations(range(4), 2)]
    reference = sum((2*(1-np.cos(step*d)) + 1-np.cos(2*step*d))/3 for d in gaps)
    close(energy(angles)/side**4, reference)
    assert sum(d*d for d in gaps) == 20
    for i in range(4):
        # Every directional single-link force occurs in a three-site line.
        forces = []
        epsilon = 1e-4
        for j in range(3):
            site = [0]*4
            site[i] = j
            delta = np.zeros_like(angles)
            delta[tuple(site)+(i,)] = epsilon
            forces.append((energy(angles+delta)-energy(angles-delta))/(2*np.sin(epsilon)))
        close(sum(forces), 0., 2e-10)
        translated = angles.copy()
        translated[..., i] += 0.41
        close(energy(translated), energy(angles))
    print("Period-three face energies, coefficient 20, and four Cartan force sums passed")


def check_frame_moment(rng):
    # The four half-turns form an adjoint rotation group with exact zero mean.
    group = np.array([np.diag(t) for t in product((-1, 1), repeat=3) if np.prod(t) == 1])
    values = rng.normal(size=(4, 3, 2))
    total = 0.
    for rotations in product(group, repeat=3):
        rows = values[0] + sum((r @ v for r, v in zip(rotations, values[1:])), start=np.zeros((3, 2)))
        total += np.vdot(rows, rows).real
    close(total / len(group)**3, np.vdot(values, values).real)
    close(np.mean([values[0] + r @ values[1] for r in group], axis=0), values[0])
    print("Fixed terminal root and mean-square frame normalization passed")


def adjoint(link):
    images = link @ PAULI @ link.conj().T
    return np.einsum("aij,bji->ab", PAULI, images).real / 2


def check_three_faces(rng):
    side = 3
    sites = list(product(range(side), repeat=4))
    links = {(x, i): random_link(rng) for x in sites for i in range(4)}
    spinor = {x: rng.normal(size=3) + 1j*rng.normal(size=3) for x in sites}

    def shift(x, i):
        return tuple((v+1) % side if j == i else v for j, v in enumerate(x))

    def seam(x, i):
        return -1 if i == 3 and x[i] == side-1 else 1

    energy = 0.
    rooted = 0.
    minimum = 0.
    for x in sites:
        forms = []
        for i in range(4):
            difference = spinor[x] - seam(x, i)*adjoint(links[x, i]) @ spinor[shift(x, i)]
            energy += np.linalg.norm(difference)**2 / 2
        for i in range(3):
            face = (links[x, 3] @ links[shift(x, 3), i] @ links[shift(x, i), 3].conj().T
                    @ links[x, i].conj().T)
            displacement = np.eye(3) - adjoint(face)
            rooted += np.linalg.norm(displacement @ spinor[x])**2
            axis, angle = axis_angle(face)
            forms.append(2*np.sin(angle)*axis)
            close(displacement.T @ displacement, 4*np.sin(angle)**2*(np.eye(3)-np.outer(axis,axis)))
        singular = np.linalg.svd(forms, compute_uv=False)
        gram = np.transpose(forms) @ forms
        close(sum(singular[1:]**2), np.linalg.eigvalsh(np.trace(gram)*np.eye(3)-gram)[0])
        minimum += sum(singular[1:]**2)*np.linalg.norm(spinor[x])**2
    assert 0 < minimum <= rooted <= 48*energy
    print("243 noncommuting rooted faces, complex adjoint test field, and thermal Laplacian bound passed")


def check_wilson_polar(fixture):
    matrices = fixture["matrices"](fixture["links"]("curved_rational"))
    wilson = matrices["grading"] @ matrices["H"]
    eigenvalues, basis = np.linalg.eigh(wilson.conj().T @ wilson)
    absolute = (basis * np.sqrt(eigenvalues)) @ basis.conj().T
    overlap = matrices["overlap"]
    laplacian = np.eye(len(wilson)) + (wilson + wilson.conj().T) / 2
    polar_remainder = overlap @ absolute
    close(laplacian, np.eye(len(wilson)) - absolute + polar_remainder + polar_remainder.conj().T)
    close((overlap + overlap.conj().T) / 2, overlap.conj().T @ overlap)
    print("192-component admitted thermal Wilson polar and half-overlap identities passed")


def check_undivided_filter(fixture, rng):
    # The augmented Pfaffian evaluates a word even with an exact fine kernel.
    pfaffian = fixture["pfaffian"]
    normal = rng.normal(size=(8, 8)) + 1j*rng.normal(size=(8, 8))
    basis = np.linalg.qr(normal)[0]
    metric_axes = np.linalg.qr(rng.normal(size=(8, 8)))[0]
    root = (metric_axes * np.linspace(0.7, 1.4, 8)) @ metric_axes.T
    rows = rng.normal(size=(6, 8)) * 0.4
    contact = rng.normal(size=(6, 6)) * 0.2
    contact = contact - contact.T
    pair = np.array([[0, 1], [-1, 0]])
    for smallest in (0., 0.125):
        values = np.array([smallest, 0.8, 1.2, 2.5])
        skew = basis @ np.kron(np.diag(values), pair) @ basis.T
        original = root @ skew @ root
        transformed = rows @ np.linalg.inv(root)
        weights = np.repeat(np.clip((1.5-values)/0.75, 0., 1.), 2)
        filtered = (basis.conj() * weights) @ basis.T
        keep = np.repeat(values > 0, 2)
        inverse_values = np.zeros_like(values)
        inverse_values[values > 0] = 1/values[values > 0]
        inverse = basis.conj() @ np.kron(np.diag(inverse_values), -pair) @ basis.conj().T
        removed = transformed @ (np.eye(8)-filtered@filtered) @ inverse @ transformed.T
        close(removed + removed.T, 0.)
        assert np.count_nonzero(keep) == np.linalg.matrix_rank(original, tol=1e-11)
        coefficients = []
        for degree in (0, 2, 4, 6):
            for subset in combinations(range(6), degree):
                indices = list(subset)
                def coefficient(kernel, reading, noise):
                    return pfaffian(np.block([[kernel, reading.T], [-reading, noise]]))
                noise = contact[np.ix_(indices, indices)]
                measured = coefficient(original, rows[indices], noise)
                restored = coefficient(skew, (transformed@filtered)[indices],
                                       noise + removed[np.ix_(indices, indices)])
                close(measured, np.linalg.det(root)*restored, tol=2e-10)
                coefficients.append(measured)
        if smallest == 0:
            assert abs(coefficients[0]) < 1e-12 and max(map(abs, coefficients[1:])) > 1e-3
    print("64 augmented source Pfaffians, including a saturated two-dimensional kernel, passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    generator = np.random.default_rng(305)
    check_terminal_transport(generator)
    check_period_three()
    check_frame_moment(generator)
    check_three_faces(generator)
    overlap_fixture = run_path(str(Path(__file__).with_name("verify_overlap.py")))
    check_wilson_polar(overlap_fixture)
    check_undivided_filter(overlap_fixture, generator)
