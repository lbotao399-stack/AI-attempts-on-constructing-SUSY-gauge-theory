"""Finite checks of the clover derivatives, source saturation and Wilson mass comparison."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp


def clover_derivatives():
    # In q=(q0,q_vec), multiplication by exp(-s T_j) on the right implements outgoing L.
    # Multiplication on the left implements incoming R.
    coords = [sp.symbols('v0:4'), sp.symbols('w0:4')]
    beta = sp.Symbol('beta')
    q = [sp.Matrix(row[1:]) for row in coords]
    current = (q[0] + q[1]) / 2

    def derivative(expr, axis):
        basis = sp.eye(3)[:, axis]
        value = 0
        for edge, variables in enumerate(coords):
            vector = q[edge]
            dc = vector[axis]/2
            cross = vector.cross(basis) if edge == 0 else basis.cross(vector)
            dv = -(variables[0]*basis+cross)/2
            value += dc*sp.diff(expr, variables[0])
            value += sum(dv[j]*sp.diff(expr, variables[j+1]) for j in range(3))
        return sp.expand(value)

    for i, j in product(range(3), repeat=2):
        second = beta*(derivative(current[j], i)+derivative(current[i], j))/2
        second += beta**2*current[i]*current[j]
        contact = (coords[0][0]+coords[1][0])/(4*beta) if i == j else 0
        assert sp.expand(second/beta**2 + contact-current[i]*current[j]) == 0
    print('Exact incoming and outgoing SU(2) kernel derivatives: nine shared-slab contacts')


def pfaffian(matrix):
    """Skew Gaussian elimination with pivoting, including singular matrices."""
    work = sp.MutableDenseMatrix(matrix)
    assert work.T == -work and work.rows % 2 == 0
    value = sp.Integer(1)
    for left in range(0, work.rows, 2):
        pivot = next((j for j in range(left+1, work.rows) if work[left, j] != 0), None)
        if pivot is None:
            return sp.Integer(0)
        right = left+1
        if pivot != right:
            work.row_swap(right, pivot)
            work.col_swap(right, pivot)
            value = -value
        entry = work[left, right]
        value *= entry
        for i in range(right+1, work.rows):
            for j in range(i+1, work.rows):
                work[i, j] += (work[right, i]*work[left, j]-work[left, i]*work[right, j])/entry
                work[j, i] = -work[i, j]
    return value


def mass_comparison():
    eye = sp.eye(2)
    charge = sp.kronecker_product(sp.eye(4), sp.Matrix([[0, 1], [-1, 0]]))
    scalar = sp.Matrix([[0, 0, 0, 0], [0, 2, 1, 0], [0, 1, 3, 0], [0, 0, 0, 1]])
    skew = sp.Matrix([[0, 0, 0, 0], [0, 0, 1, -2], [0, -1, 0, 1], [0, 2, -1, 0]])
    d0 = sp.kronecker_product(scalar, eye) + sp.kronecker_product(skew, sp.diag(1, -1))
    assert d0.T*charge == charge*d0 and d0*d0.T != d0.T*d0
    assert d0.rank() == 6
    for m in (sp.Rational(-1, 32), 0, sp.Rational(1, 32)):
        ref = abs(m) + sp.Rational(1, 81)
        actual, shifted = d0+m*sp.eye(8), d0+ref*sp.eye(8)
        gram_inv = ((shifted+shifted.T)/2).inv()
        contraction = actual*shifted.inv()
        assert (charge*contraction).T == -charge*contraction
        assert (sp.eye(8)-contraction.T*contraction).is_positive_semidefinite
        normalizer = pfaffian(charge*shifted)
        assert normalizer > 0
        for k in range(5):
            rows = sp.eye(8)[:2*k, :]
            if k >= 2:
                rows[2, 6] += 2
                rows[3, 7] -= 1
            augmented = (charge*actual).row_join(rows.T).col_join((-rows).row_join(sp.zeros(2*k)))
            numerator = pfaffian(augmented)
            assert numerator**2 == augmented.det()
            if m == 0 and k == 1:
                assert numerator != 0 and pfaffian(charge*actual) == 0
            bound_squared = normalizer**2*(1+(ref-m)/ref)**(2*k)
            bound_squared *= sp.prod((rows[j, :]*gram_inv*rows[j, :].T)[0] for j in range(2*k))
            assert numerator**2 <= bound_squared
    print('Exact complemented Pfaffians at five source orders, both mass signs and a saturated kernel')


def compact_wilson():
    # Use the same four-component gamma frame as the compact two-projection calculation.
    source = Path(__file__).resolve().parents[1]/'wilson_compact_ward_root'/'verify_ward.py'
    gamma = [np.asarray(a, dtype=complex) for a in run_path(str(source))['spin_data']()[0]]
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    u = [(3*np.eye(2)-4j*pauli[j])/5 for j in (0, 1, 2, 0)]
    rotations = [np.array([[np.trace(s@v@t@v.conj().T).real/2 for t in pauli] for s in pauli]) for v in u]
    assert all(np.linalg.norm(r.T@r-np.eye(3)) < 1e-14 for r in rotations)
    sink = np.zeros((4, 12), complex)
    probe = np.zeros((12, 4), complex)
    for mu, nu in combinations(range(4), 2):
        steps = [u[mu], u[nu], u[mu].conj().T, u[nu].conj().T]
        clover = np.zeros((2, 2), complex)
        for shift in range(4):
            loop = np.linalg.multi_dot(steps[shift:]+steps[:shift])
            clover += (loop-loop.conj().T)/8
        color = np.array([(1j*np.trace(s@clover)).real for s in pauli])
        if (mu, nu) in ((0, 1), (1, 2)):
            assert np.linalg.norm(color) > 0.1
        plane = gamma[mu]@gamma[nu]
        sink += np.kron(plane@gamma[0], color)
        probe += np.kron(plane, color[:, None])
    n = 3
    for m in (-1/2592, 0., 1/2592):
        ref = abs(m) + n**-4
        covariance = np.zeros((12, 12), complex)
        green = np.zeros_like(covariance)
        log_ratio = 0.
        for labels in product(range(n), repeat=4):
            momenta = 2*np.pi*(np.array(labels)+[0.5, 0, 0, 0])/n
            d = (4+m)*np.eye(12, dtype=complex)
            for axis, angle in enumerate(momenta):
                shift = np.exp(1j*angle)*rotations[axis]
                d -= (np.kron(np.eye(4)-gamma[axis], shift)
                      + np.kron(np.eye(4)+gamma[axis], shift.conj().T))/2
            dr = d+(ref-m)*np.eye(12)
            b = d@np.linalg.inv(dr)
            assert np.linalg.svd(b, compute_uv=False)[0] < 1+1e-13
            log_ratio += np.linalg.slogdet(b)[1]/2
            covariance += np.exp(1j*momenta[3])*np.linalg.inv(d)/n**4  # separation along axis 3
            green += np.linalg.inv((dr+dr.conj().T)/2)/n**4
        strength = np.linalg.norm(sink@covariance@probe, ord=2)
        sink_norm = np.linalg.norm(sink@green@sink.conj().T, ord=2)
        probe_norm = np.linalg.norm(probe.conj().T@green@probe, ord=2)
        upper = (1+(ref-m)/ref)*np.sqrt(sink_norm*probe_norm)
        assert strength > 0 and np.exp(log_ratio)*strength <= upper
    print('Noncommuting compact 3^4 Wilson background: full supercurrent and probe at separated sites')


def reflected_blocks():
    # Check the Schatten endpoint and the doubling steps with noncommuting marked kernels.
    transfer = sp.diag(1, sp.Rational(3, 4), sp.Rational(1, 2))
    marked = sp.Matrix([[1, 2, -1], [0, -1, 2], [-2, 1, 1]])
    parity = sp.diag(1, -1, 1)
    for period in (8, 9, 15, 16, 27):
        trace = sp.trace(transfer**period)
        exterior = period-8
        reflected = [sp.trace(marked*transfer**d*marked.T*transfer**(exterior-d))
                     for d in range(exterior+1)]
        assert max(reflected) == max(reflected[0], reflected[-1])
        for length in (3, 4):
            width = length
            centers = [1 if length == 3 else 2]
            while 2*width <= period:
                for seam in (sp.eye(3), parity):
                    lhs = sp.trace(seam*marked*transfer**(period-width))**2
                    rhs = trace*sp.trace(marked*marked.T*transfer**(period-2*width))
                    assert lhs <= rhs
                centers += [2*width-x for x in reversed(centers)]
                width *= 2
            assert len(set(centers)) == len(centers) and len(centers)*2*length > period
            if length == 4:
                cyclic_gaps = [v-u for u, v in zip(centers, centers[1:])]
                assert min(cyclic_gaps+[period+centers[0]-centers[-1]]) >= 4
    print('Positive transfer, parity removal, endpoint bounds and reflected packing on even and odd tori')


def seam_polynomial():
    # A finite Gaussian ring tests the two seam signs and the connected-derivative sign.
    a, b = sp.symbols('a b', real=True)
    matrix = 4*sp.eye(4)
    for j, weight in enumerate((a, 1, b, 1)):
        other = (j+1) % 4
        matrix[j, other] = matrix[other, j] = -weight
    slab_sign = sp.diag(1, -1, -1, 1)
    assert slab_sign*matrix*slab_sign == matrix.subs({a: -a, b: -b}, simultaneous=True)
    partition = matrix.det()
    assert partition.subs({a: 1, b: 1}) == 192
    assert partition.subs({a: 1, b: -1}) == 196
    point = {a: sp.Rational(1, 3), b: sp.Rational(-2, 3)}
    inverse = matrix.subs(point).inv()
    connected = -sp.trace(inverse*matrix.diff(a)*inverse*matrix.diff(b))
    assert sp.diff(sp.log(partition), a, b).subs(point) == connected
    print('Exact Gaussian seam test: four corner orientations and connected mixed derivative')


if __name__ == '__main__':
    clover_derivatives()
    mass_comparison()
    compact_wilson()
    reflected_blocks()
    seam_polynomial()
