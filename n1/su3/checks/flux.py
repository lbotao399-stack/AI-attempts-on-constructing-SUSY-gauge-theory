"""Independent diagnostics of the orientation; the small torus is outside the collar."""
import itertools
import numpy as np
from finite import gamma, chir


def line_index(period, b12, b34):
    n = period
    sites = list(itertools.product(range(n), repeat=4))
    X = 3 * np.eye(4*n**4, dtype=complex)
    for i, x in enumerate(sites):
        ix = slice(4*i, 4*i + 4)
        for mu in range(4):
            y = list(x)
            y[mu] = (y[mu] + 1) % n
            j = np.ravel_multi_index(tuple(y), (n,)*4)
            jx = slice(4*j, 4*j + 4)
            b = (b12, b34)[mu//2]
            phase = x[mu-1]/n**2 if mu % 2 else -x[mu+1]/n * (y[mu] == 0)
            t = (-1 if y[mu] == 0 else 1) * np.exp(2j*np.pi*b*phase)
            X[ix, jx] -= t * (np.eye(4) - gamma[mu])/2
            X[jx, ix] -= t.conjugate() * (np.eye(4) + gamma[mu])/2
    H = np.tile(np.diag(chir), n**4)[:, None] * X
    np.testing.assert_allclose(H, H.conj().T, atol=1e-14)
    ev = np.linalg.eigvalsh(H)
    if min(abs(ev)) < 1e-7:
        raise ValueError("gap closed")
    return -sum(np.sign(ev))/2


def run():
    counts = [0, 0, 0]
    for x in itertools.product((-1, 0, 1), repeat=6):
        def square(y):
            a, b, c, d, e, f = y
            return 2 * (a*f - b*e + c*d)
        q = square(x)//2
        for k in range(6):
            y = [a + 3*(i == k) for i, a in enumerate(x)]
            if (-2*square(y) - 2*q) % 6:
                raise ValueError("lift not invariant")
        counts[q % 3] += 1
    print("729 sectors by q =", counts)
    for b in ((1, 1), (1, -1), (-1, -1), (1, 0)):
        nu = line_index(4, *b)
        # End_0(line + 1 + 1) contains two line, two dual, four neutral.
        if nu != -b[0]*b[1] or (4*nu - 2*b[0]*b[1]) % 6:
            raise ValueError((b, nu))
        print(f"AP side 4 (outside collar), flux {b}, line index {nu:g}")


if __name__ == "__main__":
    run()
