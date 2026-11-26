"""Exact Clifford/derivative checks and finite thermal Ward sums on the Wilson grid."""

from itertools import combinations, combinations_with_replacement
from math import factorial
import numpy as np
import sympy as sp


PLANES = tuple(combinations(range(4), 2))


def spin_data():
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
    gamma = [sp.diag(1, 1, -1, -1)]
    for matrix in pauli:
        gamma.append(sp.BlockMatrix([[sp.zeros(2), sp.I * matrix],
                                     [-sp.I * matrix, sp.zeros(2)]]).as_explicit())
    chi = [gamma[i] * gamma[j] for i, j in PLANES]
    mixing = [gamma[j] if i == 0 else sp.zeros(4) for i, j in PLANES]
    current = [matrix * gamma[0] for matrix in chi]
    return gamma, (chi, mixing, current)


def trace_tensor():
    """Axes are probe, sink, projection, propagator component, sink plane, probe plane."""
    gamma, sinks = spin_data()
    tensor = np.zeros((2, 3, 2, 5, 6, 6), dtype=int)
    for kind, sink in enumerate(sinks):
        for trace, projection in enumerate((sp.eye(4), gamma[0])):
            for spin, component in enumerate([sp.eye(4)] + gamma):
                for a, left in enumerate(sink):
                    prefactor = -projection * left * component
                    for b, right in enumerate(sinks[0]):
                        entry = sp.trace(prefactor * right)
                        assert entry.is_Integer
                        tensor[int(PLANES[b][0] != 0), kind, trace, spin, a, b] = int(entry)
    return tensor


def symbolic_checks(tensor):
    q, z, G, L, H, U = sp.symbols('q z G L H U', real=True)
    covariance = sp.zeros(6)
    for i in (1, 2):
        e, b = PLANES.index((0, i)), PLANES.index((i, 3))
        covariance[e, e] = -3 * q**2 * G
        covariance[b, b] = 3 * q**2 * G
        covariance[e, b] = covariance[b, e] = 3 * sp.I * q * L
    def channels(curvature, spin):
        result = np.einsum('okpcab,c,ab->okp', tensor.astype(object), np.array(spin, dtype=object),
                           np.array(curvature, dtype=object), optimize=True)
        return np.vectorize(sp.expand)(result)
    def derivative(f, wave):
        return sp.expand(sp.diff(f, G)*L + sp.diff(f, L)*q**2*G
                         - sp.diff(f, H)*U - sp.diff(f, U)*(wave**2+z**2)*H)

    nonzero = channels(covariance, [z*H, U, 0, 0, sp.I*q*H])
    zero = channels(sp.diag(-2, -2, -2, 1, 1, 1), [z*H, U, 0, 0, 0])
    W = q**2*(G*U - L*H)
    for probe in (0, 1):
        assert sp.expand(nonzero[probe, 0, 1] - 24*W) == 0
        for array, wave in ((nonzero, q), (zero, 0)):
            for projection in (0, 1):
                assert sp.expand(derivative(array[probe, 2, projection], wave)
                                 + z*array[probe, 0, projection]) == 0
            dt1 = derivative(array[probe, 1, 0], wave)
            dt2 = derivative(array[probe, 1, 1], wave)
            factor = z if probe == 0 else 0
            assert sp.expand(dt2 - factor*array[probe, 0, 1]) == 0
            target = 24*q**2*(q**2*G*H - L*U) if wave == q else 0
            assert sp.expand(factor*array[probe, 0, 0]-dt1-target) == 0
    assert sp.expand(sum(zero[:, 0, 1]) - 36*U) == 0
    assert sp.Rational(factorial(7), 5*2**4*factorial(3)) == sp.Rational(21, 2)


def grid_orbits(period):
    """Separate signed spatial permutations; the traced channels are spatial scalars."""
    labels = np.array(list(combinations_with_replacement(range(period//2+1), 3)))
    weights = np.full(len(labels), 6)
    weights[(labels[:, 0] == labels[:, 1]) | (labels[:, 1] == labels[:, 2])] = 3
    weights[labels[:, 0] == labels[:, 2]] = 1
    weights *= 2**np.sum((labels != 0) & (2*labels != period), axis=1)
    assert np.sum(weights) == period**3
    return 2*np.pi*labels/period, weights


def clover_gram(time, spatial):
    momenta = np.column_stack((time, spatial))
    wave = 2*np.sin(momenta/2)
    half = np.cos(momenta/2)
    curl = np.zeros((len(time), 6, 4), dtype=complex)
    for a, (i, j) in enumerate(PLANES):
        curl[:, a, j] = half[:, i]*half[:, j]*wave[:, i]
        curl[:, a, i] = -half[:, i]*half[:, j]*wave[:, j]
    # Analytic continuation of the real-axis Gram polynomial to the two poles.
    return curl @ curl.transpose(0, 2, 1)


def finite_channels(period, mass, tensor):
    momenta, weights = grid_orbits(period)
    spatial = momenta[1:]
    defects = 2*np.sin(spatial/2)**2
    temporal_b = 2*np.arcsinh(np.sqrt(defects.sum(axis=1)/2))
    gram = clover_gram(1j*temporal_b, spatial)
    sine = np.sin(spatial)
    w = defects.sum(axis=1)
    b = 1+mass+w
    temporal_f = 2*np.arcsinh(np.sqrt(((mass+w)**2 + (sine**2).sum(axis=1))/(4*b)))
    scalar = (w*w + (defects**2).sum(axis=1)+2*mass*(1+w)+mass**2)/(4*b*b*np.sinh(temporal_f))
    def projected(t):
        # Evaluate (4) by both temporal poles; all separations here exceed the clover contact radius.
        near, far = np.exp(-t*temporal_b), np.exp(-(period-t)*temporal_b)
        norm = 3/(2*np.sinh(temporal_b)*(-np.expm1(-period*temporal_b)))
        X = (gram*near[:, None, None] + gram.conj()*far[:, None, None])*norm[:, None, None]
        near, far = np.exp(-t*temporal_f), np.exp(-(period-t)*temporal_f)
        norm = 1 + np.exp(-period*temporal_f)
        Y = np.column_stack((scalar*(near-far)/norm, (near+far)/(2*b*norm),
                             1j*sine*((near-far)/(2*b*np.sinh(temporal_f)*norm))[:, None]))
        cov = np.einsum('k,kab,kc->cab', weights[1:], X, Y, optimize=True)
        power = 1 + mass
        forward, backward = power**(period-t-1), power**(t-1)
        zero = np.array([forward-backward, forward+backward, 0, 0, 0])/(2*(power**period+1))
        cov += np.einsum('ab,c->cab', np.diag([-2]*3+[1]*3)/period, zero)
        traces = (period*np.einsum('okpcab,cab->okp', tensor, cov, optimize=True)).real
        return np.concatenate((traces, traces.sum(axis=0, keepdims=True)))
    t = period//3
    current = projected(t)
    difference = period*(projected(t+1) - projected(t-1))/2
    c1, c2 = current[:, 0, :].T
    tau1, tau2 = difference[:, 1, :].T
    s1, s2 = difference[:, 2, :].T
    determinant = c1*tau2 - c2*tau1
    return determinant, period**3*(s2*tau1-s1*tau2)/determinant


def continuum_coefficients(radius):
    grid = np.arange(-radius, radius+1, dtype=float)
    x = 2*np.pi*np.array(np.meshgrid(grid, grid, grid, indexing="ij")).reshape(3, -1)
    x = x[:, np.any(x != 0, axis=0)]
    q = np.linalg.norm(x, axis=0)
    w = q*(np.exp(-2*q/3)+np.exp(-4*q/3))/(2*(-np.expm1(-2*q)))
    L = (q**4+np.sum(x**4, axis=0))/8
    return np.sum(L*w)/(np.array([12, 6, 9])/24 + np.sum(w))



def signed_window_checks():
    # Rank-two Wilson hops reduce the link polynomial to two exterior powers of SO(3).
    gamma, _ = spin_data()
    for direction in gamma:
        assert (sp.eye(4)-direction).rank() == 2
    u, v, w = sp.symbols("u v w", real=True)
    skew = sp.Matrix([[0, -w, v], [w, 0, -u], [-v, u, 0]])
    denominator = 1 + u*u + v*v + w*w
    rotation = sp.eye(3) + 2*(skew + skew**2)/denominator
    assert (rotation.cofactor_matrix() - rotation).applyfunc(sp.factor) == sp.zeros(3)
    assert sp.factor(rotation.det()) == 1
    angular = sp.Rational(9, 4)*256*(12*2**3)*9**4*225*2**5*14
    assert 4*angular == 146279772979200
    assert sp.Rational(17, 4**16) < sp.Rational(1, 8*1016064)
    assert sp.Rational(14, 4*angular) <= sp.Rational(1, 900*2**5)

    # Verify the interval change for the closed-path logarithm.
    M, b, x = sp.symbols("M b x", positive=True)
    ratio = (M-b)/(M+b)
    cosine = (2*x-M**2-b**2)/(M**2-b**2)
    assert sp.factor((M+b)**2*(1 + 2*ratio*cosine + ratio**2)/4 - x) == 0


if __name__ == '__main__':
    signed_window_checks()
    traces = trace_tensor()
    symbolic_checks(traces)
    print("Exact continuum traces, Ward derivatives, zero-mode determinant factors and 21/2 passed.")
    limits = continuum_coefficients(14)
    assert np.max(abs(limits-continuum_coefficients(12))) < 1e-8
    assert 0 < limits[0] < limits[2] < limits[1]
    print("Reference sums at separation 1/3 (electric, magnetic, full):", limits)
    errors = []
    for period in (24, 48, 72):
        det, shift = finite_channels(period, 0, traces)
        assert np.all(det > 0)
        errors.append(np.abs(shift-limits))
        print(f"N={period}, compact leading N^4 Ward masses at bare mass zero:", shift)
    assert np.all(errors[2] < errors[1]) and np.all(errors[1] < errors[0])
    for zeta in (-2000, 100):
        determinant, value = finite_channels(72, zeta/72**4, traces)
        assert np.all(determinant > 0)
        assert np.all(np.sign(value) == np.sign(zeta))
