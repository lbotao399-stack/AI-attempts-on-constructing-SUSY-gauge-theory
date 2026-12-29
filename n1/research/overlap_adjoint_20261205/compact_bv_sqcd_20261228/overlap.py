"""Small, dense reference implementation of regulator.md (NumPy).

Site, spin, real color within each field. Fundamental generators are
anti-Hermitian. All Pfaffians below are oriented, with a positive exponent.
The gauge collar integral and the integration over configurations are analytic
inputs, not approximated here. Exponential costs preclude use as an RG solver.
"""
import numpy as np

_I = np.eye(4)
_pauli = (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]))
GAMMA = tuple(np.kron(_pauli[1], p) for p in _pauli) + (np.kron(_pauli[0], np.eye(2)),)
CHI = np.diag([1, 1, -1, -1])
C = np.kron(np.diag([-1, 1]), 1j * _pauli[1]).real
CP = C @ ((_I + CHI) / 2)
CM = C - CP


def su_generators(n):
    """Return an orthonormal basis for -2 Re tr, in Pauli order at n=2."""
    if n < 2:
        raise ValueError("SU(n) needs n >= 2")
    result = []
    for j in range(1, n):
        for i in range(j):
            u = np.zeros((n, n))
            u[i, j] = 0.5
            result.extend([-1j * (u + u.T), u.T - u])
        h = np.zeros(n)
        h[:j], h[j] = 1, -j
        result.append(-1j * np.diag(h) / np.sqrt(2 * j * (j + 1)))
    return np.array(result)


def realify(r):
    """Underlying real representation of complex matrices, including batches."""
    return np.concatenate((np.concatenate((r.real, -r.imag), axis=-1),
                           np.concatenate((r.imag, r.real), axis=-1)), axis=-2)


def adjoint(links, basis):
    """Ad(L) in a -2 Re tr orthonormal anti-Hermitian basis."""
    u = links[..., None, :, :]
    images = u @ basis @ u.conj().swapaxes(-1, -2)
    ans = 2 * np.einsum("aij,...bij->...ab", basis.conj(), images)
    if np.max(np.abs(ans.imag)) > 1.e-10:
        raise ValueError("non-real adjoint")
    return ans.real


def spin_lift(s, volume, r):
    return np.kron(np.eye(volume), np.kron(s, np.eye(r)))


def overlap(links, shape):
    """Return the full half-normalized overlap and minimum |H| on a real block.

    links[x,mu] transports from x+mu to x. Cut signs are applied here, so
    links must be periodic. The spectral check does not test the gauge collar.
    """
    vol = int(np.prod(shape))
    r = links.shape[-1]
    if (len(shape) != 4 or any(k < 2 or k % 2 for k in shape)
            or links.shape != (vol, 4, r, r) or not np.isrealobj(links)):
        raise ValueError("expected four even periods and real color hops")
    if not np.allclose(links @ links.swapaxes(-2, -1), np.eye(r), atol=1.e-11, rtol=0):
        raise ValueError("non-orthogonal color hops")
    width = 4 * r
    size = width * vol
    b = 3 * np.eye(size, dtype=complex)
    for x, loc in enumerate(np.ndindex(*shape)):
        sx = slice(x * width, (x + 1) * width)
        for mu, gamma in enumerate(GAMMA):
            dst = list(loc)
            dst[mu] = (dst[mu] + 1) % shape[mu]
            y = np.ravel_multi_index(tuple(dst), shape)
            sy = slice(y * width, (y + 1) * width)
            sign = -1 if dst[mu] == 0 else 1
            # += is essential for period two, including the wraparound bond.
            b[sx, sy] += (sign / 2) * np.kron(gamma - _I, links[x, mu])
            b[sy, sx] -= (sign / 2) * np.kron(gamma + _I, links[x, mu].T)
    ch = np.tile(np.repeat(np.diag(CHI), r), vol)
    h = ch[:, None] * b
    if not np.allclose(h, h.conj().T, rtol=0, atol=1.e-11):
        raise ArithmeticError("Wilson kernel is not Hermitian")
    evals, evecs = np.linalg.eigh(h)
    gap = np.min(abs(evals))
    if gap**2 < 0.5 - 1.e-11:
        raise ValueError("outside the proved Wilson spectral band")
    polar = (evecs * np.sign(evals)) @ evecs.conj().T
    return (np.eye(size) + ch[:, None] * polar) / 2, gap


def kinetic(links, shape, phi):
    """The periodic scalar kinetic energy, without spin cuts."""
    f = phi.reshape(*shape, -1)
    return sum(np.linalg.norm(np.einsum("xij,xj->xi", links[:, mu],
                                       np.roll(f, -1, axis=mu).reshape(phi.shape)) - phi)**2
               for mu in range(4))


def moment(phi, generators):
    """Real moments at all sites. generators = dW(T_a)."""
    return np.einsum("xi,aij,xj->xa", phi.conj(), 1j * generators, phi).real


def sqcd_matrix(dg, dw, phi, generators, y, hessian=None, summed=False):
    """Full matrix (8) in order gluino, auxiliary, matter, auxiliary.

    hessian[x,i,j] is the complex symmetric superpotential Hessian.
    summed=True changes (eta,X) to (eta,L=eta+X), determinant one.
    It is useful for evaluating large scalar inputs without cancellation.
    """
    vol, n = phi.shape
    d = generators.shape[0]
    a, b = 4 * vol * d, 4 * vol * n
    if (dg.shape != (a, a) or dw.shape != (b, b) or generators.shape != (d, n, n)
            or not np.isrealobj(generators)
            or not np.allclose(generators + generators.swapaxes(-1, -2), 0)):
        raise ValueError("inconsistent real color blocks")
    if hessian is not None and (hessian.shape != (vol, n, n)
                                or not np.allclose(hessian, hessian.swapaxes(-1, -2))):
        raise ValueError("expected a symmetric Hessian at every site")
    result = np.zeros((2 * (a + b),) * 2, dtype=complex)
    for start, size, r, dr in ((0, a, d, dg), (2 * a, b, n, dw)):
        s1 = slice(start, start + size)
        s2 = slice(start + size, start + 2 * size)
        cr = spin_lift(C, vol, r)
        result[s1, s1] = cr @ dr
        result[s2, s2] = -cr
        if summed:
            result[s1, s1] -= cr
            result[s2, s1] = result[s1, s2] = cr
    yy = y * np.einsum("xi,aij->xaj", phi.conj(), 1j * generators)
    for x in range(vol):
        gs = [slice(j + 4*d*x, j + 4*d*(x+1)) for j in ([a] if summed else [0, a])]
        fs = [slice(2*a + j + 4*n*x, 2*a + j + 4*n*(x+1))
              for j in ([b] if summed else [0, b])]
        cross = np.kron(CP, yy[x]) + np.kron(CM, yy[x].conj())
        for i in gs:
            for j in fs:
                result[i, j] += cross
                result[j, i] -= cross.T
        if hessian is not None:
            m = hessian[x]
            mass = (np.kron(CP, m) + np.kron(CM, m.conj())) / 2
            for i in fs:
                for j in fs:
                    result[i, j] += mass
    return result


def log_pfaffian(matrix, panel=24):
    """Oriented phase and log magnitude by pivoted skew Schur elimination.

    Batch updates for speed. An exactly zero pivot column means a zero
    coefficient. Near-zero floating pivots do not certify exact rank.
    """
    a = np.array(matrix, dtype=complex, copy=True)
    n = len(a)
    if (panel < 1 or a.shape != (n, n) or not np.isfinite(a).all()
            or not np.allclose(a + a.T, 0, atol=1.e-9)):
        raise ValueError("expected a finite skew matrix and positive panel width")
    if n % 2:
        return 0j, -np.inf
    phase, logabs = 1. + 0j, 0.
    for base in range(0, n, 2 * panel):
        end = min(base + 2 * panel, n)
        u = np.zeros(((end - base) // 2, n), dtype=complex)
        v = np.zeros_like(u)

        def row(i, start, count):
            return (a[i, start:] + v[:count, i] @ u[:count, start:]
                    - u[:count, i] @ v[:count, start:])

        for k, i in enumerate(range(base, end, 2)):
            head = row(i, i + 1, k)
            j = i + 1 + int(np.argmax(abs(head)))
            pivot = head[j - i - 1]
            if pivot == 0:
                return 0j, -np.inf
            if j != i + 1:
                ix = [i + 1, j]
                a[ix, :] = a[ix[::-1], :]
                a[:, ix] = a[:, ix[::-1]]
                u[:, ix] = u[:, ix[::-1]]
                v[:, ix] = v[:, ix[::-1]]
                head[0], head[j-i-1] = head[j-i-1], head[0]
                phase *= -1
            phase *= pivot / abs(pivot)
            logabs += np.log(abs(pivot))
            u[k, i + 2:] = head[1:]
            v[k, i + 2:] = row(i + 1, i + 2, k) / pivot
        delta = v[:, end:].T @ u[:, end:]
        a[end:, end:] += delta - delta.T
    return phase, logabs


def source_pfaffian(a, rows):
    """Return phase and log magnitude of (6), without solving against a."""
    k = len(rows)
    if k == 0:
        return log_pfaffian(a)
    phase, size = log_pfaffian(np.block([[a, rows.T], [-rows, np.zeros((k, k))]]))
    return (-1)**(k*(k-1)//2) * phase, size
