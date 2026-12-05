"""Replay the inversion-symmetric period-two Bloch example on the original half overlap."""
from itertools import product
from pathlib import Path
from runpy import run_path

import numpy as np


def cell_overlap(fixture, links, momentum):
    sites = fixture["SITES"]
    spin, grading, _ = fixture["spin_matrices"]()
    eye = np.eye(12 * len(sites))
    chirality = np.kron(np.eye(len(sites)), np.kron(np.array(grading, complex), np.eye(3)))
    wilson = -eye.astype(complex)
    for axis, gamma in enumerate(spin):
        shift = np.zeros_like(wilson)
        for site in sites:
            row = 12 * fixture["SITE_INDEX"][site]
            column = 12 * fixture["SITE_INDEX"][fixture["neighbor"](site, axis)]
            rotation = fixture["adjoint"](links[site, axis])
            shift[row:row+12, column:column+12] = (
                np.exp(1j * momentum[axis]) * np.kron(np.eye(4), rotation)
            )
        spin_action = np.kron(np.eye(len(sites)), np.kron(np.array(gamma, complex), np.eye(3)))
        wilson += eye - (shift + shift.conj().T)/2 + spin_action @ (shift - shift.conj().T)/2
    hermitian = chirality @ wilson
    assert np.max(np.abs(hermitian - hermitian.conj().T)) < 1e-12
    values, vectors = np.linalg.eigh(hermitian)
    assert min(abs(values)) > 0.7
    return (eye + chirality @ (vectors * np.sign(values)) @ vectors.conj().T)/2


def main():
    fixture = run_path(str(Path(__file__).with_name("verify_overlap.py")))
    sites = fixture["SITES"]
    links = {
        (site, axis): fixture["cayley_link"](
            axis % 3, (-1)**(site[axis] + site[(axis+1) % 4]) / 6000
        )
        for site in sites for axis in range(4)
    }
    for (site, axis), link in links.items():
        reflected = fixture["neighbor"](site, axis)  # -x = x on the two-cell
        assert np.max(abs(links[reflected, axis] - link.conj().T)) == 0
    caps = fixture["plaquette_caps"](links)
    assert 0 < caps["fundamental"] < 1/240
    free = fixture["links"]("free")
    harmonics = np.array([
        [(-1)**sum(i*j for i, j in zip(site, wave)) for wave in product(range(2), repeat=4)]
        for site in sites
    ])/4
    transform = np.kron(harmonics, np.eye(12))
    zero = transform.T @ cell_overlap(fixture, links, (0, 0, 0, 0)) @ transform
    schur = zero[:12, :12] - zero[:12, 12:] @ np.linalg.solve(zero[12:, 12:], zero[12:, :12])
    assert np.linalg.norm(schur, 2) < 2e-12
    assert np.count_nonzero(np.linalg.svd(zero, compute_uv=False) < 2e-12) == 12
    print("periodic auxiliary fiber: 12 zero modes and a vanishing constant Schur block")
    for side in (32, 96, 288):
        momentum = (0, 2*np.pi/side, 0, np.pi/side)
        actual = np.linalg.svd(cell_overlap(fixture, links, momentum), compute_uv=False)
        reference = np.linalg.svd(cell_overlap(fixture, free, momentum), compute_uv=False)
        assert np.min(actual/reference) > 0.99
        print(f"N={side}: all {len(actual)} thermal singular values exceed 0.99 of their free partners")


if __name__ == "__main__":
    main()
