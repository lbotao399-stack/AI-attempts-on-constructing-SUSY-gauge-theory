"""Numerical Hilbert-block and old-incidence tests, independent of Lean."""
import numpy as np


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def unitary(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))[0]


def op(a):
    return np.linalg.norm(a, ord=2)


def ky(a, rank):
    return np.linalg.norm(np.linalg.svd(a, compute_uv=False)[:rank])


def trial(rng, cells, rank, kernel, old):
    side = 10
    n = cells*side
    plus = unitary(rng, n)
    minus = unitary(rng, n)
    low = rank+2
    heights = np.r_[np.linspace(4, 1, rank), 1-1e-8, 0.03]
    l = plus[:, kernel:kernel+low]
    r = minus[:, kernel:kernel+low]
    h = 1.e-6
    # The two omitted orthogonal complements include any zero blocks.
    z = (l*heights) @ r.T
    high = h*(plus[:, kernel+low:] @ minus[:, kernel+low:].T)
    full = z + high
    observed = np.arange(n) >= old
    cells_at = np.arange(n)//side
    nu = 1.
    U, labels = [], []
    for c in range(cells):
        rows = observed & (cells_at != c)
        # At a fixed tuple, evaluate precisely the old deletion and the
        # old-plus-one-box restriction used in the block estimate.
        nu = min(nu, np.linalg.svd(r[rows], compute_uv=False)[-1])
        block = np.flatnonzero((cells_at == c) & observed &
                               (np.arange(n) % side >= 1) & (np.arange(n) % side < side-1))
        constraints = np.c_[plus[:, :kernel], full[:, :old]][block]
        if constraints.shape[1]:
            q = np.linalg.qr(constraints, mode="complete")[0][:, kernel+old:]
        else:
            q = np.eye(len(block))
        u = np.zeros((n, q.shape[1]), dtype=complex)
        u[block] = q
        U.append(u)
        labels.extend([c]*q.shape[1])
    U = np.hstack(U)
    check(np.linalg.norm(U.conj().T @ plus[:, :kernel]) < 1.e-10, "kernel")
    check(np.linalg.norm(U.conj().T @ full[:, :old]) < 1.e-10, "old incidence")
    trace = np.linalg.norm(U.conj().T @ l[:, :rank])**2
    # Low rank can lose most of its signal to the old incidences.
    # In that case test the actual trace estimate and the small-rank
    # branch separately. Do not impose (4) on an arbitrary narrow frame.
    signal = bool(trace >= nu**2*rank/32)
    if not signal:
        check(nu**2*rank < 32*cells*(kernel+old), ("small rank", trace))
    check(nu**4 >= 64*h, ("window", nu))
    near = cells_at[observed, None] == np.asarray(labels)[None, :]
    A = z.T[observed] @ U.conj()
    J = high.T[observed] @ U.conj()
    K = ky(A, rank)
    check(K >= nu*np.sqrt(trace)-1.e-11, "adjoint test")
    check(ky(near*A, rank)**2 <= (1-nu**2)*K**2+1.e-10, "near contraction")
    check(op(J) <= h+1.e-11 and op(near*J) <= h+1.e-11, "high price")
    far = (~near)*(A+J)
    bottom = (1-np.sqrt(1-nu**2))*K-2*h*np.sqrt(rank)
    check(ky(far, rank) >= bottom-1.e-10, "far compressed")
    if signal:
        check(bottom >= nu**4*np.sqrt(rank)/32-1.e-10, "rank gain")
    # Check the actual non-Hermitian row convention, with simultaneous
    # kernel and old-row deletions already imposed.
    read = (U.conj().T @ full[:, observed]).T
    check(np.linalg.norm(read-A-J) < 1.e-10, "transpose")
    return signal


def counterexample(n):
    # A single height with a whole tied space. Individual Fourier basis
    # vectors are flat but the subspace contains all point masses.
    a = np.arange(n)
    spin = np.array([[0., 1.], [-1., 0.]])
    f = np.exp((2j*np.pi/n)*np.outer(a, a))/np.sqrt(n)
    project = f @ f.conj().T
    z = np.kron(project, spin)
    near = np.kron(np.eye(n), np.ones((2, 2)))
    check(np.allclose(abs(f)**2, 1/n), "flat")
    check(np.linalg.norm((1-near)*z) < 1.e-10, "no separated signal")
    check(abs(np.linalg.norm(z)**2-2*n) < 1.e-10, "positive rank")


def main():
    rng = np.random.default_rng(50419)
    cases = [trial(rng, cells, rank, kernel, old) for cells in (4, 5, 6)
             for rank in (2, 4, 10, 16) for kernel in (0, 2) for old in (0, 1, 2)
             for _ in range(5)]
    for n in (2, 4, 9, 16, 31):
        counterexample(n)
    check(0 < sum(cases) < len(cases), "both outcomes")
    print(f"PASS {len(cases)} complex block tests ({sum(cases)} with retained trace, "
          f"{len(cases)-sum(cases)} small-rank exceptions), "
          "5 tied-space negative controls")


if __name__ == "__main__":
    main()
