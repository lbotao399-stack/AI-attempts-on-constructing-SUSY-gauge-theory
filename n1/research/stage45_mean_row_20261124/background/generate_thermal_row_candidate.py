"""Floating candidate generation ONLY; the separate checker uses exact integers.

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
background-locality agent. Task stage45-mean-row-20261124, Issue 83.
No numerical diagnostic printed here is a certified bound.
"""

from itertools import product
from pathlib import Path
import base64
import hashlib
import json
import zlib

import numpy as np


BASE = Path(__file__).resolve().parent
INPUT_COMMIT = "dc83e119eb1fd5ed4f85ca69f6e56087546cc824"
PR73_COMMIT = "666f5a0dbfa2b79e97d8958f76fa791bce7504b5"


def generate():
    # EXACTLY the pinned stage35/sources/verify_source_probe.py convention.
    identity_two = np.eye(2, dtype=complex)
    pauli = [
        np.array([[0, 1], [1, 0]], complex),
        np.array([[0, -1j], [1j, 0]], complex),
        np.array([[1, 0], [0, -1]], complex),
    ]
    zero = np.zeros((2, 2), complex)
    gamma = np.array([np.diag([1, 1, -1, -1]).astype(complex)] + [
        np.block([[zero, 1j * sigma], [-1j * sigma, zero]])
        for sigma in pauli
    ])
    identity_four = np.eye(4, dtype=complex)
    coarse_shape = (4, 4, 4, 4)
    fine_shape = (12, 12, 12, 12)
    aliases = np.array(list(product((-1, 0, 1), repeat=4)))
    axes = [
        2 * np.pi * np.fft.fftfreq(4) + (np.pi / 4 if mu == 0 else 0)
        for mu in range(4)
    ]
    axes = [(axis + np.pi) % (2 * np.pi) - np.pi for axis in axes]
    momentum = np.array(list(product(*axes)))
    fine_momentum = (momentum[:, None, :] + 2 * np.pi * aliases[None, :, :]) / 3
    average = np.prod((1 + 2 * np.cos(fine_momentum)) / 3, axis=-1)
    wilson_scalar = np.sum(1 - np.cos(fine_momentum), axis=-1)
    wilson_vector = np.sin(fine_momentum)
    denominator = wilson_scalar ** 2 + np.sum(wilson_vector ** 2, axis=-1)
    assert np.all(denominator > 0)  # Actual antiperiodic finite momenta.
    covariance = (
        wilson_scalar[..., None, None] * identity_four
        - 1j * np.einsum("plm,mab->plab", wilson_vector, gamma)
    ) / denominator[..., None, None]
    averaged = np.einsum("pl,plab->pab", average ** 2, covariance)
    terms = np.einsum(
        "plab,pbc->plac", covariance, np.linalg.inv(identity_four + averaged)
    ) * average[..., None, None] / 9

    # The integer checker uses original cells 3X+{0,1,2}^4.
    # Here centered offset (1,-1,1,-1) means original offset (2,0,2,0).
    centered_offset = (1, -1, 1, -1)
    original_offset = (2, 0, 2, 0)
    selected_spin = 2

    def symbol(offset):
        phase = np.exp(1j * np.einsum("plm,m->pl", fine_momentum, offset))
        return np.einsum("pl,plab->pab", phase, terms)

    coarse_coordinates = np.indices(coarse_shape)
    thermal_phase = np.exp(1j * np.pi * coarse_coordinates[0] / 4)
    row_kernel = np.fft.fftn(
        symbol(centered_offset).reshape(coarse_shape + (4, 4)), axes=range(4)
    ) / 256 / thermal_phase[..., None, None]
    target_row = row_kernel[..., selected_spin, :]
    phase = np.conj(target_row) / np.where(
        np.abs(target_row) > 1e-13, np.abs(target_row), 1
    )
    phase[np.abs(target_row) <= 1e-13] = 1

    source_denominator = 65537
    source_real = np.rint(65536 * phase.real).astype(np.int64)
    source_imaginary = np.rint(65536 * phase.imag).astype(np.int64)
    assert np.all(source_real ** 2 + source_imaginary ** 2
                  <= source_denominator ** 2)
    source = (source_real + 1j * source_imaginary) / source_denominator
    sign = -np.ones(coarse_shape)
    sign[(0, 0, 0, 0)] = 1
    source_transforms = [
        np.fft.fftn(source / thermal_phase[..., None],
                    axes=range(4)).reshape(-1, 4),
        np.fft.fftn(sign[..., None] * source / thermal_phase[..., None],
                    axes=range(4)).reshape(-1, 4),
    ]
    candidates = [np.empty(fine_shape + (4,), complex) for _ in range(2)]
    for offset in aliases:
        mean_symbol = symbol(offset)
        positions = tuple(3 * coarse_coordinates[mu] + int(offset[mu]) + 1
                          for mu in range(4))
        for candidate, transformed_source in zip(candidates, source_transforms):
            values = np.fft.ifftn(
                np.einsum("pab,pb->pa", mean_symbol, transformed_source)
                .reshape(coarse_shape + (4,)), axes=range(4)
            ) * thermal_phase[..., None]
            candidate[positions] = values

    candidate_denominator = 16 * source_denominator
    integer_candidates = np.stack([
        np.stack([
            np.rint(candidate.real * candidate_denominator),
            np.rint(candidate.imag * candidate_denominator)
        ], axis=-1).astype("<i4")
        for candidate in candidates
    ])
    integer_source = np.stack([source_real, source_imaginary],
                              axis=-1).astype("<i4")
    raw = integer_source.tobytes(order="C") + integer_candidates.tobytes(order="C")
    packed = zlib.compress(raw, level=9)
    output = {
        "schema_version": 1,
        "task_id": "stage45-mean-row-20261124",
        "issue": 83,
        "input_commit": INPUT_COMMIT,
        "pr73_commit": PR73_COMMIT,
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro, background-locality agent",
        "status": "candidate data; claims require the separate exact checker",
        "gamma_convention": "stage35_20261124/sources/verify_source_probe.py",
        "fine_shape": list(fine_shape),
        "coarse_shape": list(coarse_shape),
        "source_denominator": source_denominator,
        "candidate_denominator": candidate_denominator,
        "selected_fine_site": list(original_offset),
        "selected_spin_zero_based": selected_spin,
        "selected_color_zero_based": 0,
        "encoding": "base85(zlib(little-endian signed int32))",
        "layout": [
            "source[4,4,4,4,4,2]",
            "candidate_plus[12,12,12,12,4,2]",
            "candidate_minus[12,12,12,12,4,2]"
        ],
        "real_imaginary_axis": ["real", "imaginary"],
        "source_integer_count": int(integer_source.size),
        "candidate_integer_count_each": int(integer_candidates[0].size),
        "raw_bytes": len(raw),
        "raw_sha256": hashlib.sha256(raw).hexdigest(),
        "payload": base64.b85encode(packed).decode("ascii"),
    }
    destination = BASE / "thermal_row_rational_candidate.json"
    destination.write_text(json.dumps(output, indent=2) + "\n")
    observed = original_offset + (selected_spin,)
    diagnostic = np.sqrt(3) * (
        4 * candidates[0][observed] - candidates[1][observed]
    ).real / 3
    print(json.dumps({
        "scope": "floating generation diagnostics only",
        "candidate_file": destination.name,
        "candidate_file_bytes": destination.stat().st_size,
        "raw_bytes": len(raw),
        "compressed_bytes": len(packed),
        "uncertified_selected_mean": float(diagnostic),
        "run_next": "verify_thermal_row_exact.py",
    }, indent=2))


if __name__ == "__main__":
    generate()
