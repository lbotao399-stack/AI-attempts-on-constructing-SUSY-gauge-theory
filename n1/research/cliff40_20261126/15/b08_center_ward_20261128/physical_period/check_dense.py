"""Compare the matrix-free driver with the published dense Schur solve at side four."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np


HERE = Path(__file__).resolve().parent
REFERENCE = "5c12a45b9af8253e236a7a7b3513906907ccb7db"
MODULES = "n1/research/october_ym_majorana_20261124/wilson/ward_ensemble"


def compare(binary, directory, hot, mass):
    from spatial_ward import measure_spatial_average
    from ward_sample import BIVECTOR, sink_rows
    from wilson_gauge import curvature, geometry, mul

    path = directory / "links"
    tolerance = 1e-11
    result = subprocess.run(
        [str(binary), "4", "321", str(hot), "1", str(mass), str(tolerance), "768", str(path)],
        check=True, capture_output=True, text=True, env={**os.environ, "OMP_NUM_THREADS": "1"},
    )
    records = [line.split() for line in result.stdout.splitlines()]
    solves = [r for r in records if r[0] == "solve"]
    rows = [r for r in records if r[0] == "row"]
    assert [int(r[2]) for r in solves] == list(range(4))
    assert [int(r[2]) for r in rows] == list(range(3))
    assert all(float(r[1]) == mass for r in solves + rows)
    observed = np.array([[float(v) for v in row[3:7]] for row in rows])

    # C++ increments time first. The dense reference increments space coordinate 3 first.
    links = np.fromfile(path, np.float64).reshape(4, 4, 4, 4, 4, 4)
    links = links.transpose(3, 2, 1, 0, 4, 5).reshape(-1, 4, 4)
    commutator = mul(links[:, 0], links[:, 1]) - mul(links[:, 1], links[:, 0])
    assert np.max(np.linalg.norm(commutator, axis=1)) > 0.1
    geo = geometry(4)
    times = geo[0][:, 0]
    origins = np.flatnonzero(times == 0)
    dense = measure_spatial_average(links, geo, mass, origins)
    target = np.asarray(dense["channels"])[2]
    np.testing.assert_allclose(observed[:, :2], target, atol=2e-10, rtol=0)
    np.testing.assert_allclose(observed[:, 2:], 0, atol=2e-10, rtol=0)

    # Independently reconstruct one complete source per column and the weighted sink row norms.
    field, _ = curvature(links, geo)
    source = np.einsum("xpi,pdb->xdib", field[origins], BIVECTOR) / len(origins)
    source_norms = np.linalg.norm(source.reshape(-1, 4), axis=0)
    residuals = np.array([float(r[4]) for r in solves])
    np.testing.assert_allclose([float(r[5]) for r in solves], source_norms, atol=0, rtol=2e-13)
    assert np.all((0 <= residuals) & (residuals <= tolerance * source_norms))
    factors = []
    for channel, row in enumerate(sink_rows(field)):
        weights = (times == 1).astype(float) if channel == 0 else (
            (times == 2).astype(float) - (times == 0).astype(float)
        ) / 2
        weighted = weights[:, None, None, None] * row
        column_norms = np.sqrt(np.sum(np.abs(weighted) ** 2, axis=(0, 2, 3)))
        factors.append(column_norms @ residuals)
    np.testing.assert_allclose([float(r[7]) for r in rows], factors, atol=0, rtol=2e-13)
    print(f"hot={hot} mass={mass:+.17g} max_readout_difference={abs(target-observed[:, :2]).max():.6g}"
          f" max_dense_residual={dense['source_residual']:.6g}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, help="existing compiled ward.cpp driver")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        directory = Path(scratch)
        for name in ("wilson_gauge", "ward_sample", "hermitian", "spatial_ward"):
            contents = subprocess.check_output(
                ["git", "-C", str(HERE), "show", f"{REFERENCE}:{MODULES}/{name}.py"]
            )
            (directory / f"{name}.py").write_bytes(contents)
        sys.path.insert(0, str(directory))
        binary = args.binary.resolve() if args.binary else directory / "ward"
        if args.binary is None:
            subprocess.run(["c++", "-std=c++17", "-O2", str(HERE / "ward.cpp"), "-o", str(binary)],
                           check=True)
        for hot in (0, 1):
            for mass in (-1 / 2592, 1 / 2592):
                compare(binary, directory, hot, mass)


if __name__ == "__main__":
    main()
