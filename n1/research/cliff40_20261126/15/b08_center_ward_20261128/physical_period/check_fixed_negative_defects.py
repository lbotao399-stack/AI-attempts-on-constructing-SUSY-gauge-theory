"""Exact finite-field replay of the rough-site Wilson reduction on a thermal tube."""
import numpy as np


PRIME = 65537
I = 256  # I squared equals -1 in this field.


def solve(matrix, rhs):
    """Solve a square linear system over the prime field, keeping every RHS."""
    work = np.column_stack((matrix, rhs)) % PRIME
    size = len(matrix)
    for col in range(size):
        pivots = np.flatnonzero(work[col:, col])
        if not len(pivots):
            raise ArithmeticError(f"singular replay matrix at column {col}")
        pivot = col + pivots[0]
        work[[pivot, col]] = work[[col, pivot]]
        row = (work[col] * pow(int(work[col, col]), -1, PRIME)) % PRIME
        work -= work[:, col, None] * row[None, :]
        work %= PRIME
        work[col] = row
    return work[:, size:]


def fixture(period):
    """One spatial site, three adjoint loops, antiperiodic time, and two pulses."""
    identity = np.eye(2, dtype=np.int64)
    zero = np.zeros_like(identity)
    pauli = (np.array([[0, 1], [1, 0]]), np.array([[0, -I], [I, 0]]),
             np.diag([1, -1]))
    gamma = [np.diag([1, 1, -1, -1])]
    gamma.extend(np.block([[zero, I * v], [-I * v, zero]]) % PRIME for v in pauli)
    shifts = [np.eye(3*period, dtype=np.int64) for _ in range(4)]
    forward = np.roll(np.eye(period, dtype=np.int64), 1, axis=1)
    forward[-1, 0] = -1
    shifts[0] = np.kron(forward, np.eye(3, dtype=np.int64))
    shifts[1][:3, :3] = [[0, -1, 0], [1, 0, 0], [0, 0, 1]]
    shifts[2][3:6, 3:6] = [[1, 0, 0], [0, 0, -1], [0, 1, 0]]
    identity = np.eye(12*period, dtype=np.int64)
    inv2 = pow(2, -1, PRIME)
    mass = -pow(2592, -1, PRIME)
    real = (4+mass)*identity
    skew = np.zeros_like(real)
    for g, shift in zip(gamma, shifts, strict=True):
        real -= inv2*np.kron(np.eye(4, dtype=np.int64), shift+shift.T)
        skew += inv2*np.kron(g, shift-shift.T)
    return (real+skew) % PRIME, (real-skew) % PRIME


def main():
    period = 28
    D, adjoint = fixture(period)
    A = adjoint @ D % PRIME
    size = len(A)
    identity = np.eye(size, dtype=np.int64)
    time = np.arange(size) % (3*period) // 3
    # Only temporal edges adjoining either pulse can carry a rough face.
    corners = [period-1, 0, 1, 2]
    distance = np.min([np.minimum((time-x) % period, (x-time) % period)
                       for x in corners], axis=0)
    regular = np.flatnonzero(distance > 4)
    marked = np.flatnonzero(distance <= 4)
    assert len(regular) and len(marked) and np.any((D @ adjoint-adjoint @ D) % PRIME)
    for z in (0, pow(10368**2, -1, PRIME)):
        matrix = (A-z*identity) % PRIME
        Q = matrix[np.ix_(regular, regular)]
        B = matrix[np.ix_(regular, marked)]
        C = matrix[np.ix_(marked, regular)]
        elimination = solve(Q, B)
        schur = (matrix[np.ix_(marked, marked)] - C @ elimination) % PRIME
        rhs = np.column_stack((np.arange(size), np.arange(size)**2+11)) % PRIME
        local = solve(Q, rhs[regular])
        answer = np.empty_like(rhs)
        answer[marked] = solve(schur, (rhs[marked]-C @ local) % PRIME)
        answer[regular] = (local-elimination @ answer[marked]) % PRIME
        assert np.array_equal(matrix @ answer % PRIME, rhs)
        if z == 0:
            # A^{-1}D^*D = I on every source column.
            assert np.array_equal(solve(A, adjoint @ (D @ rhs % PRIME) % PRIME), rhs)
    # Compression before the polynomial gives the same rows outside its light cone.
    keep = np.zeros(size, dtype=bool)
    keep[regular] = True
    compressed = A * keep[:, None] * keep[None, :]
    full_probe = rhs.copy()
    regular_probe = rhs * keep[:, None]
    for k in range(4):
        far = distance > 4+2*k
        assert np.any(far) and np.array_equal(full_probe[far], regular_probe[far])
        full_probe = A @ full_probe % PRIME
        regular_probe = compressed @ regular_probe % PRIME
    print(f"{size} Wilson rows, {len(marked)} marked coordinates, "
          "two Schur shifts, inverse reconstruction and four propagation orders passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable the certificate assertions")
    main()
