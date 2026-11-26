"""Verify a full SU(2) temporal-link fiber from integer Green columns and the shifted Schur gap."""

import argparse
import base64
from fractions import Fraction
import gzip
import hashlib
from math import isqrt
import json
from pathlib import Path
import sys
import zlib

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[1]))
from certify_stencil import adjoint_numerators
from ward_sample import PROJECTORS
from wilson_gauge import geometry


def archived_field(directory, seed, digest):
    chunks = bytearray()
    for line in gzip.decompress(
        (directory / "cluster.rows.gz").read_bytes()
    ).splitlines():
        payload, crc = line.rsplit(b" ", 1)
        if zlib.crc32(payload) != int(crc):
            raise ValueError("Corrupt cluster record")
        row = json.loads(payload)
        if (
            row["kind"] == "field_chunk"
            and row["seed"] == seed
            and row["storage"] == "i32"
        ):
            assert row["offset"] == len(chunks)
            chunks.extend(base64.b64decode(row["payload"], validate=True))
    raw = zlib.decompress(chunks)
    assert hashlib.sha256(raw).hexdigest() == digest
    return np.frombuffer(raw, dtype="<i4").reshape(1296, 4, 4)


def sqrt_upper(value):
    root = isqrt(int(value))
    return root + int(root * root < value)


def verify(directory, info, witness):
    field = archived_field(directory, info["seed"], info["field_sha256"])
    coords, forward, backward = geometry(6)
    site = 0
    neighbor = int(forward[site, 0])
    raw = gzip.decompress(witness.read_bytes())
    bits = 42
    scale = 1 << bits
    columns = np.frombuffer(raw, dtype="<i8").reshape(2, 1296, 4, 3, 12).astype(object)
    mass = Fraction(info["mass"])
    onsite = 4 + mass
    # Floor the nine exact rational contributions separately, component by component.
    residual = onsite.numerator * columns // onsite.denominator
    rhs = np.eye(12, dtype=int)
    residual[0, site, 2:, :, :] -= scale * rhs[:6].reshape(2, 3, 12)
    residual[0, neighbor, :2, :, :] -= scale * rhs[6:].reshape(2, 3, 12)
    rot, denom = adjoint_numerators(field)
    for axis in range(4):
        plus = rot[:, axis].copy()
        if axis == 0:
            plus[coords[:, 0] == 5] *= -1
        back = backward[:, axis]
        for sense, (shift, color, div) in enumerate(
            (
                (forward[:, axis], plus, denom[:, axis]),
                (back, plus[back].transpose(0, 2, 1), denom[back, axis]),
            )
        ):
            spin = 2 * PROJECTORS[2 * axis + sense]
            real = spin.real.astype(int)
            imag = spin.imag.astype(int)
            assert np.array_equal(spin, real + 1j * imag)
            rotated = color[:, None] @ columns[:, shift]
            spin_denominator = 2 * div[:, None, None, None]
            for j, (linear, mixed) in enumerate(((real, -imag), (imag, real))):
                contribution = linear @ rotated[0].reshape(
                    1296, 4, 36
                ) + mixed @ rotated[1].reshape(1296, 4, 36)
                residual[j] += -contribution.reshape(1296, 4, 3, 12) // spin_denominator
    # The true residual in grid units lies in [residual, residual+9] at every real coordinate.
    envelope = np.maximum(abs(residual), abs(residual + 9))
    residual_norm = Fraction(sqrt_upper(np.sum(envelope**2)), scale)
    selected = np.concatenate([columns[:, site, :2], columns[:, neighbor, 2:]], axis=1)
    projected = Fraction(sqrt_upper(np.sum(selected**2)), scale)
    entire = Fraction(sqrt_upper(np.sum(columns**2)), scale)
    schur_gap = Fraction(info["margin"])
    assert info["sign"] == -1 and schur_gap > 0
    inverse = (onsite + 16 / onsite) / schur_gap + 1 / onsite
    error = inverse * residual_norm
    restricted = projected + error
    assert restricted < Fraction(1, 6)
    full_columns = entire + error
    updated_inverse = inverse + 2 * full_columns**2 / (1 - 2 * restricted)
    perturbation = Fraction(8, 1 << 20) + Fraction(1, 1 << 16)
    assert inverse < 36177 and full_columns < 2 and updated_inverse < 36193
    tube_projected = restricted + full_columns**2 * perturbation / (
        1 - inverse * perturbation
    )
    assert inverse * perturbation < 1 and tube_projected < Fraction(1, 6)
    assert 1 / updated_inverse - perturbation > Fraction(1, 1 << 18)
    return dict(
        seed=info["seed"],
        mass=str(mass),
        field_sha256=info["field_sha256"],
        columns_sha256=hashlib.sha256(raw).hexdigest(),
        grid_bits=bits,
        negative_inertia=info["negative"],
        site=site,
        forward_neighbor=neighbor,
        direction=0,
        residual_frobenius_upper=str(residual_norm),
        approximate_projected_frobenius_upper=str(projected),
        full_dirac_inverse_upper=str(inverse),
        projected_inverse_upper=str(restricted),
        column_norm_upper=str(full_columns),
        whole_fiber_inverse_upper=str(updated_inverse),
        tube_projected_upper=str(tube_projected),
        tube_dirac_gap_lower=str(1 / updated_inverse - perturbation),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=HERE.parent)
    args = parser.parse_args()
    results = [
        verify(args.directory, info, HERE / f"link-columns-{info['seed']}.i64.gz")
        for info in json.loads((args.directory / "verified-fields.json").read_text())
    ]
    print(json.dumps(results, indent=2))
