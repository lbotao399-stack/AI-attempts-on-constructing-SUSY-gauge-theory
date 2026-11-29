"""Compare the odd-period stencil against a direct sparse Wilson matrix."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.sparse import bsr_matrix
from scipy.sparse.linalg import spsolve


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path, help="Pinned ward_ensemble source directory")
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.reference.resolve()))
    from wilson_gauge import curvature
    from ward_sample import BIVECTOR, GAMMA, PROJECTORS, shifts, sink_rows

    n = 3
    coords = np.indices((n,) * 4).reshape(4, -1).T
    index = np.arange(n**4).reshape((n,) * 4)
    geo = (coords, *[np.stack([np.roll(index, shift, axis=mu).ravel()
                               for mu in range(4)], axis=1) for shift in (-1,1)])
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "links"
        run = subprocess.run([str(args.binary.resolve()), "3", "555", "0", "1",
                              "0.00038580246913580245,-0.00038580246913580245", "1e-12", "768", str(path)],
                             check=True, capture_output=True, text=True)
        links = np.fromfile(path).reshape((n,)*4+(4,4)).transpose(3,2,1,0,4,5).reshape(-1,4,4)
    walk, rot = shifts(links, geo)
    field, _ = curvature(links, geo)
    source = np.zeros((len(coords),4,3,4), dtype=complex)
    at_zero = coords[:,0] == 0
    source[at_zero] = np.einsum("xpi,pdb->xdib", field[at_zero], BIVECTOR) / n**3
    for m in (1/2592, -1/2592):
        blocks = []
        columns = []
        for site in range(n**4):
            blocks.append((4+m) * np.eye(12))
            columns.append(site)
            for d in range(8):
                blocks.append(-np.kron(PROJECTORS[d], rot[d,site]))
                columns.append(walk[d,site])
        matrix = bsr_matrix((np.array(blocks), np.array(columns), np.arange(0,9*(n**4+1),9)),
                            shape=(12*n**4,12*n**4)).tocsc()
        solution = spsolve(matrix, source.reshape(-1,4)).reshape(-1,4,3,4)
        values = []
        for j, row in enumerate(sink_rows(field)):
            matrix_element = np.zeros((4,4), dtype=complex)
            for time, weight in ([(1,1)] if not j else [(2,.5),(0,-.5)]):
                sl = coords[:,0] == time
                matrix_element -= weight*np.einsum("xaib,xbid->ad",row[sl],solution[sl])
            values.append([np.trace(matrix_element), np.trace(GAMMA[0]@matrix_element)])
        rows = [s.split() for s in run.stdout.splitlines() if s.startswith("row ") and float(s.split()[1])==m]
        measured = np.array([[float(r[3])+1j*float(r[5]),float(r[4])+1j*float(r[6])] for r in rows])
        assert measured.shape == (3,2)
        np.testing.assert_allclose(measured,values,rtol=0,atol=2e-10)
    print("All twelve odd-period projections match the direct sparse Wilson solve.")


if __name__ == "__main__":
    main()
