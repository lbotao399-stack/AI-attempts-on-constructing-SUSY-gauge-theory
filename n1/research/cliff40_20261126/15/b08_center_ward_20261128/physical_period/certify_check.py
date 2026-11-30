"""Compare the binary64 enclosure with a gauge transform of an exactly solved field."""

import argparse
import os
from pathlib import Path
import struct
import subprocess
import tempfile

import sympy as sp


HERE = Path(__file__).resolve().parent
HALF = sp.Rational(1, 2)


def mul(a, b):
    w, x, y, z = a
    v, i, j, k = b
    return (w*v-x*i-y*j-z*k, w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i, w*k+x*j-y*i+z*v)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def adj(q):
    basis = ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    return sp.Matrix.hstack(*(sp.Matrix(mul(mul(q, axis), inv(q))[1:]) for axis in basis))


def fixture(path, side, mass_sign=1, projected=None):
    unit = (1, 0, 0, 0)
    links = [tuple(HALF*x for x in direction) for direction in
             ((1, 1, 1, 1), (1, -1, 1, 1), (1, 1, -1, 1), (1, 1, 1, -1))]
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)] + [
        sp.zeros(2).row_join(sp.I*p).col_join((-sp.I*p).row_join(sp.zeros(2))) for p in pauli
    ]

    chi = [sp.zeros(4) for _ in range(3)]
    mixing = [sp.zeros(4) for _ in range(3)]
    for mu in range(4):
        for nu in range(mu+1, 4):
            edges = [links[mu], links[nu], inv(links[mu]), inv(links[nu])]
            for offset in range(4):
                q = unit
                for step in range(4):
                    q = mul(q, edges[(step+offset) % 4])
                for c in range(3):
                    chi[c] += HALF*q[c+1]*gamma[mu]*gamma[nu]
                    if mu == 0:
                        mixing[c] += HALF*q[c+1]*gamma[nu]

    # All spatial translates coincide before the site gauge transformation.
    # Build the time-circle Wilson operator with its temporal seam.
    dw = (4+sp.Rational(mass_sign, 2592))*sp.eye(12*side)
    for t in range(side):
        for mu in range(4):
            for direction in (-1, 1):
                y = t + (direction if mu == 0 else 0)
                seam = -1 if y < 0 or y >= side else 1
                transport = adj(links[mu])
                if direction < 0:
                    transport = transport.T
                block = HALF*sp.kronecker_product(sp.eye(4)-direction*gamma[mu], transport)
                dw[12*t:12*t+12, 12*(y%side):12*(y%side)+12] -= seam*block
    electric = [gamma[0]*vertex for vertex in mixing]
    rhs = sp.zeros(12*side, 4)
    for s in range(4):
        for c in range(3):
            rhs[3*s+c, :] = chi[c][s, :]/side**3
    sources = rhs
    if projected is not None:
        electric_rhs = sp.zeros(12*side, 4)
        for s in range(4):
            for c in range(3):
                electric_rhs[3*s+c, :] = electric[c][s, :]/side**3
        sources = rhs.row_join(electric_rhs)
    numerator, denominator = dw.to_DM().solve_den(sources.to_DM())
    physical = (numerator.to_Matrix()/numerator.domain.to_sympy(denominator)).applyfunc(sp.expand)
    assert (dw*physical-sources).applyfunc(sp.expand) == sp.zeros(*sources.shape)
    if projected is not None:
        electric_solution = physical[:,4:]
        physical = physical[:,:4]
        magnetic = [f-e for f,e in zip(chi, electric)]
        for t in range(side):
            shift = t-side//3
            for sink, blade in enumerate((electric,magnetic)):
                row = sp.Matrix(4,12,lambda i,j: blade[j%3][i,j//3])
                for source, solution in enumerate((electric_solution,physical-electric_solution)):
                    matrix = -side**3 * row * solution[12*t:12*t+12,:]
                    for col in range(4):
                        projected[col,shift,sink,source] = sp.expand((1 if col < 2 else -1)*matrix[col,col])
    values = []
    for channel, matrices in enumerate((chi, mixing, [x*gamma[0] for x in chi])):
        row = sp.Matrix(4, 12, lambda i, j: matrices[j % 3][i, j // 3])
        slab = physical[12:24, :] if channel == 0 else (physical[24:36, :]-physical[:12, :])/2
        readout = -side**3*row*slab
        values.append([sp.simplify((proj*readout).trace()) for proj in (sp.eye(4), gamma[0])])
    assert all(v.is_Rational and v != 0 for row in values for v in row)

    # Record dyadic real and imaginary components. Inject a known error to
    # exercise the residual enlargement alongside the outward arithmetic.
    def rounded(z):
        re, im = z.expand(complex=True).as_real_imag()
        return sp.Rational(float(re)) + sp.I*sp.Rational(float(im))
    stored = physical.applyfunc(rounded)
    for col in range(4):
        stored[3*col, col] = rounded(stored[3*col, col]+sp.Rational(1, 2**39))
    stored_columns = stored
    if projected is not None:
        stored_electric = electric_solution.applyfunc(rounded)
        for col in range(4):
            stored_electric[3*col,col] = rounded(stored_electric[3*col,col]+sp.I*sp.Rational(1,2**40))
        stored_columns = sp.Matrix.hstack(*(v for col in range(4) for v in (stored[:,col],stored_electric[:,col])))
    sink_squares = [[] for _ in range(4)]
    sink_norm_squares = [[] for _ in range(4)]
    dual_squares = [[] for _ in range(4)]
    applied = dw*stored
    for channel, matrices in enumerate((chi, mixing, [x*gamma[0] for x in chi])):
        row = sp.Matrix(4,12,lambda i,j: matrices[j%3][i,j//3])
        slab = stored[12:24,:] if channel==0 else (stored[24:36,:]-stored[:12,:])/2
        entries = -side**3*row*slab
        for spin in range(4):
            squared=sum(sp.Abs(v)**2 for v in row.row(spin))*side**3
            sink_norm_squares[spin].append(squared if channel==0 else squared/2)
            # Test D x against J L^dagger on exactly the slices used by the
            # independent matrix construction. The common gamma5 sign cancels.
            target=sp.zeros(12*side,1)
            slices=((1,-1),) if channel==0 else ((0,HALF),(2,-HALF))
            for t,weight in slices:
                for component in range(12):
                    target[12*t+component]=weight*sp.conjugate(row[spin,(component+6)%12])
            diff=target-applied[:,spin]
            dual_squares[spin].append((sp.simplify(side**3*sum(abs(z)**2 for z in diff)),
                                       sp.simplify(side**3*sum(abs(z)**2 for z in stored[:,spin]))))
        for col in range(4):
            sink_squares[col].extend(sp.simplify(abs(entries[spin,col])**2) for spin in range(4))
    residual = rhs-dw*stored
    norm_squared = [sp.simplify(side**3*sum(abs(z)**2 for z in residual[:, j])) for j in range(4)]
    assert all(n > 0 for n in norm_squared)

    # Hurwitz units have signed-permutation adjoints here. The gauge transform
    # preserves the rounded spinor values without any further rounding.
    gauges = (unit, (0, 1, 0, 0), links[0], inv(links[1]))
    rotations = [adj(q) for q in gauges]
    def label(coords):
        return sum((1, 2, 3, 1)[i]*c for i, c in enumerate(coords)) % 4
    coords = [tuple((site // side**i) % side for i in range(4)) for site in range(side**4)]
    with path.open("wb") as stream:
        for site, coord in enumerate(coords):
            for mu, u in enumerate(links):
                neighbor = list(coord)
                neighbor[mu] = (neighbor[mu]+1) % side
                q = mul(mul(gauges[label(coord)], u), inv(gauges[label(neighbor)]))
                # The postpass must normalize each stored quaternion. Factors
                # vary by link, and one has no finite binary reciprocal.
                scale = (1, sp.Rational(9, 8), sp.Rational(3, 4))[(site+mu) % 3]
                stream.write(struct.pack("=4d", *(float(scale*z) for z in q)))
        for col in range(stored_columns.cols):
            rotated = {}
            for t in range(side):
                for h, rotation in enumerate(rotations):
                    at = sp.kronecker_product(sp.eye(4), rotation)*stored_columns[12*t:12*t+12, col]
                    rotated[t, h] = b"".join(struct.pack("=dd", *(float(v) for v in z.as_real_imag()))
                                              for z in at)
            for coord in coords:
                stream.write(rotated[coord[0], label(coord)])
    gram=sp.zeros(3)
    for mu in range(1,4):
        for nu in range(mu+1,4):
            cycle=[links[mu],links[nu],inv(links[mu]),inv(links[nu])]
            for start in range(4):
                loop=unit
                for step in range(4):
                    loop=mul(loop,cycle[(start+step)%4])
                v=sp.Matrix(loop[1:])
                gram+=v*v.T
    second=(gram.trace()**2-(gram*gram).trace())/2
    return values, norm_squared, second/(32*gram.trace()), sink_squares, sink_norm_squares, dual_squares


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--side", type=int, choices=(3, 4, 5), default=4)
    parser.add_argument("--openmp", action="store_true")
    parser.add_argument("--spatial-endpoint", type=int, choices=(-1,1),
                        help="check the spatial gap and the selected exact mass")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        projected = {}
        values, residuals, gap, sink_squares, sink_norm_squares, dual_squares = fixture(
            root/"input", args.side, args.spatial_endpoint or 1, projected)
        flags = ["-fopenmp"] if args.openmp else []
        subprocess.run([args.cxx, "-std=c++17", "-O2", "-fno-fast-math", "-ffp-contract=off",
                        *flags, str(HERE/"certify_fixture.cpp"), "-o", str(root/"test")], check=True)
        command = [str(root/"test"), str(root/"input"), str(args.side)]
        if args.spatial_endpoint is not None:
            command.append(str(args.spatial_endpoint))
        lines = subprocess.check_output(command, text=True,
                                       env={**os.environ, "OMP_NUM_THREADS": "2", "WARD_TEST_SINK_BOUNDS": "1", "WARD_TEST_PLANES":"1"}).splitlines()
        if args.spatial_endpoint is not None:
            tag,hex_gap=lines.pop(0).split()
            assert tag=="spatial_gap"
            lower=sp.Rational(float.fromhex(hex_gap))
            assert 0 <= gap-lower < sp.Rational(1,10**12) and lower > sp.Rational(1,2592)
            print(f"Spatial gap bound encloses the rational fixture from below: {gap}")
        projected_lines=[line.split() for line in lines if line.startswith("test_plane ")]
        assert len(projected_lines)==len(projected)==16*args.side
        for _, col,shift,sink,source,*bounds in projected_lines:
            target = projected.pop(tuple(map(int,(col,shift,sink,source))))
            bounds = [sp.Rational(float.fromhex(v)) for v in bounds]
            for value,lo,hi in zip(target.as_real_imag(),bounds[::2],bounds[1::2],strict=True):
                assert lo <= value <= hi and hi-lo < sp.Rational(1,10000)
        assert not projected
        print(f"{16*args.side} exact complex spin-column plane contractions enclosed across all {args.side} time sheets")
        lines=[line for line in lines if not line.startswith("test_plane ")]
        for col in range(4):
            tag,index,*bounds=lines.pop(0).split()
            assert tag=="sink_norms" and int(index)==col and len(bounds)==3
            for squared,bound in zip(sink_norm_squares[col],bounds):
                value=sp.Rational(float.fromhex(bound))**2
                assert squared<=value<squared+sp.Rational(1,10**6)
            for ch in range(3):
                tag,i,j,*bounds=lines.pop(0).split()
                assert (tag,int(i),int(j))==("dual_test",col,ch) and len(bounds)==2
                for value,target in zip(bounds,dual_squares[col][ch],strict=True):
                    square=sp.Rational(float.fromhex(value))**2
                    assert target<=square<target+sp.Rational(1,10**6)
            tag, index, *bounds=lines.pop(0).split()
            assert tag=="sink_bounds" and int(index)==col and len(bounds)==12
            for squared, bound in zip(sink_squares[col], bounds):
                upper=sp.Rational(float.fromhex(bound))
                assert squared <= upper**2 < squared+sp.Rational(1,10**9)
        print("12 exact sink norms, 12 dual residuals and iterate norms, and 48 complex sink magnitudes enclosed")
        assert len(lines) == 7
        for col, line in enumerate(lines[:4]):
            label, index, upper = line.split()
            assert label == "cert_residual" and int(index) == col
            square = sp.Rational(float.fromhex(upper))**2
            assert residuals[col] <= square < sp.Rational(101, 100)*residuals[col]
        for channel, line in enumerate(lines[4:]):
            label, index, *bounds = line.split()
            assert label == "cert_row" and int(index) == channel
            bounds = [sp.Rational(float.fromhex(v)) for v in bounds]
            for value, lo, hi in zip(values[channel], bounds[::2], bounds[1::2], strict=True):
                assert lo < value < hi and hi-lo < sp.Rational(1, 10000)
        print("4 exact squared residuals and 6 exact rational readouts enclosed")


if __name__ == "__main__":
    main()
