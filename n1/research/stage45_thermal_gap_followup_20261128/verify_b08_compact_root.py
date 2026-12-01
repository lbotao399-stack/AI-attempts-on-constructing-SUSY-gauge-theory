"""Finite checks of the plaquette coordinates and compact scalar mass probe."""

from itertools import product

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
from scipy.spatial.transform import Rotation


def sites(periods):
    return tuple(product(*(range(period) for period in periods)))


def step(x, direction, amount, periods):
    result = list(x)
    result[direction] = (result[direction] + amount) % periods[direction]
    return tuple(result)


def quaternion_product(a, b):
    """Exact multiplication of signed coordinate unit quaternions."""
    left_scalar, *left_vector = a
    right_scalar, *right_vector = b
    x, y, z = left_vector
    u, v, w = right_vector
    return (
        left_scalar * right_scalar - (x * u + y * v + z * w),
        left_scalar * u + right_scalar * x + y * w - z * v,
        left_scalar * v + right_scalar * y + z * u - x * w,
        left_scalar * w + right_scalar * z + x * v - y * u,
    )


def quaternion_inverse(a):
    return a[0], -a[1], -a[2], -a[3]


UNIT = (1, 0, 0, 0)
QUATERNIONS = tuple(tuple(sign if k == axis else 0 for k in range(4))
                    for axis in range(4) for sign in (-1, 1))


def check_plaquette_coordinates(size, rng):
    periods = (size,) * 4
    edges = tuple((x, axis) for x in sites(periods) for axis in range(4))
    tree = {(x, axis) for x, axis in edges if not any(x[:axis]) and x[axis] < size - 1}
    configuration = {(x, axis): UNIT if (x, axis) in tree else QUATERNIONS[rng.integers(8)]
                     for x, axis in edges}

    def face(x, mu, nu):
        a = configuration[x, mu]
        b = configuration[step(x, mu, 1, periods), nu]
        c = configuration[step(x, nu, 1, periods), mu]
        d = configuration[x, nu]
        return quaternion_product(quaternion_product(a, b),
                                  quaternion_inverse(quaternion_product(d, c)))

    first = sorted(
        ((x, mu) for x, mu in edges if any(x[:mu])),
        key=lambda edge: sum(edge[0][:edge[1]]),
    )
    second = sorted(
        ((x, mu) for x, mu in edges if not any(x[:mu]) and x[mu] == size - 1
         and any(x[mu + 1:])),
        key=lambda edge: sum(edge[0][edge[1] + 1:]),
    )
    holonomies = {(x, mu): configuration[x, mu] for x, mu in edges
                 if x[mu] == size - 1 and sum(x) == size - 1}
    assert len(holonomies) == 4
    rebuilt = {**{edge: UNIT for edge in tree}, **holonomies}
    selected = set()

    def first_face(x, mu):
        nu = next(j for j in range(mu) if x[j])
        parent = step(x, nu, -1, periods)
        return parent, nu, mu

    def second_face(x, mu):
        nu = next(j for j in range(mu + 1, 4) if x[j])
        parent = step(x, nu, -1, periods)
        return parent, mu, nu

    for x, mu in first:
        selected.add(first_face(x, mu))
    for x, mu in second:
        selected.add(second_face(x, mu))
    assert len(selected) == len(first) + len(second) == 3 * size**4 - 3

    # First recover the nonwrapping links from the faces with fixed tree roots.
    for x, mu in first:
        if x[mu] == size - 1:
            continue
        parent, nu, _ = first_face(x, mu)
        rebuilt[x, mu] = quaternion_product(face(parent, nu, mu), rebuilt[parent, mu])
    # Those side links serve as known coefficients in all second-sweep faces.
    for x, mu in second:
        parent, _, nu = second_face(x, mu)
        a = rebuilt[step(parent, mu, 1, periods), nu]
        b = rebuilt[parent, nu]
        u = rebuilt[parent, mu]
        h = face(parent, mu, nu)
        rebuilt[x, mu] = quaternion_product(
            quaternion_product(quaternion_inverse(b), quaternion_inverse(h)),
            quaternion_product(u, a))
    # Complete the wrapping descendants in the first sweep.
    for x, mu in first:
        if x[mu] == size - 1:
            parent, nu, _ = first_face(x, mu)
            rebuilt[x, mu] = quaternion_product(face(parent, nu, mu), rebuilt[parent, mu])
    assert rebuilt == configuration
    return len(selected)


PAULI = tuple(np.array(a, dtype=complex) for a in
              ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))
GAMMA = tuple(np.kron(PAULI[0], a) for a in PAULI) + (np.kron(PAULI[1], np.eye(2)),)
FINE_PERIODS = (3, 3, 3, 6)
COARSE_PERIODS = tuple(n // 3 for n in FINE_PERIODS)


def block_sparse(blocks, shape):
    rows, cols, values = [], [], []
    block_indices = np.arange(12)
    for row, col, block in blocks:
        rows.extend(np.repeat(12 * row + block_indices, 12))
        cols.extend(np.tile(12 * col + block_indices, 12))
        values.extend(block.ravel())
    return sparse.coo_matrix((values, (rows, cols)), shape=shape).tocsc()


def fixture(U, B, periodic, mass, local_site=None, local_mass=0.0):
    fine = sites(FINE_PERIODS)
    coarse = sites(COARSE_PERIODS)
    index_f = {x: i for i, x in enumerate(fine)}
    index_c = {x: i for i, x in enumerate(coarse)}
    d_blocks, q_blocks = [], []
    for x, i in index_f.items():
        d_blocks.append((i, i, (mass + 4 + (local_mass if x == local_site else 0)) * np.eye(12)))
        for mu, gamma in enumerate(GAMMA):
            y = step(x, mu, 1, FINE_PERIODS)
            j = index_f[y]
            seam = -1 if not periodic and mu == 3 and x[mu] == FINE_PERIODS[mu] - 1 else 1
            forward = seam * U[x, mu]
            d_blocks.append((i, j, -np.kron((np.eye(4) - gamma) / 2, forward)))
            d_blocks.append((j, i, -np.kron((np.eye(4) + gamma) / 2, forward.T)))
        root = tuple(n // 3 for n in x)
        current = tuple(3 * n for n in root)
        transport = np.eye(3)
        for mu in range(4):
            while current[mu] < x[mu]:
                transport = transport @ U[current, mu]
                current = step(current, mu, 1, FINE_PERIODS)
        q_blocks.append((index_c[root], i, np.kron(np.eye(4), transport) / 9))
    df, dc = 12 * len(fine), 12 * len(coarse)
    D = block_sparse(d_blocks, (df, df))
    Q = block_sparse(q_blocks, (dc, df))
    L = D + Q.conj().T @ Q
    factor = splu(L.tocsc())
    # One nontrivial retained displacement. The even tie goes backward.
    y = (0, 0, 0, 1)
    transports = np.vstack([np.eye(12), (-1 if not periodic else 1)
                            * np.kron(np.eye(4), B[y, 3])]).astype(complex)
    solution = factor.solve(Q.conj().T @ transports)
    output = transports - Q @ solution
    derivative = Q @ factor.solve(solution)
    value = np.trace(output[:12]).real / 12
    mass_slope = np.trace(derivative[:12]).real / 12
    if local_site is None:
        return value, mass_slope

    # A single scalar site mass mark in the same pinned Wilson operator.
    offset = 12 * index_f[local_site]
    marked = slice(offset, offset + 12)
    mark_input = np.zeros_like(solution)
    mark_input[marked] = solution[marked]
    marked_slope = np.trace((Q @ factor.solve(mark_input))[:12]).real / 12
    mark_input[marked] = np.eye(12)
    local_mark = np.trace(factor.solve(mark_input)[marked]).real / 2
    body_log = np.log(abs(factor.U.diagonal())).sum() / 2
    return value, mass_slope, marked_slope, local_mark, body_log


def check_mass_projection(rng):
    fine, coarse = sites(FINE_PERIODS), sites(COARSE_PERIODS)
    fg, cg = [(x, mu) for x in fine for mu in range(4)], [(x, mu) for x in coarse for mu in range(4)]
    base_f = {edge: np.eye(3) for edge in fg}
    base_c = {edge: np.eye(3) for edge in cg}
    mass = -1 / 7000
    flat_periodic = fixture(base_f, base_c, True, mass)
    assert np.allclose(flat_periodic, (mass / (1 + mass), 1 / (1 + mass)**2), atol=2e-13)
    flat = np.array(fixture(base_f, base_c, False, mass))
    vectors_f = rng.normal(size=(len(fg), 3))
    vectors_c = rng.normal(size=(len(cg), 3))
    deviations = []
    for angle in (0.003, 0.0015, 0.00075):
        U = dict(zip(fg, Rotation.from_rotvec(angle * vectors_f).as_matrix()))
        B = dict(zip(cg, Rotation.from_rotvec(angle * vectors_c).as_matrix()))
        deviations.append(np.array(fixture(U, B, False, mass)) - flat)
    deviations = np.array(deviations)
    ratios = deviations[:-1] / deviations[1:]
    assert np.all(abs(ratios - 4) < 0.04)
    g_f = dict(zip(fine, Rotation.random(len(fine), random_state=rng).as_matrix()))
    g_b = {x: g_f[tuple(3 * n for n in x)] for x in coarse}
    U_g = {key: g_f[key[0]] @ U[key] @ g_f[step(*key, 1, FINE_PERIODS)].T for key in fg}
    B_g = {key: g_b[key[0]] @ B[key] @ g_b[step(*key, 1, COARSE_PERIODS)].T for key in cg}
    assert np.allclose(fixture(U_g, B_g, False, mass), flat + deviations[-1], atol=5e-13)
    print("Periodic flat mass projection and derivative:", flat_periodic)
    print("Thermal angle-halving ratios (mass, derivative):", ratios.tolist())
    print("Full gauge transformation check passed on the thermal compact fixture.")


if __name__ == "__main__":
    rng = np.random.default_rng(8128)
    for size in (2, 3, 4, 5):
        for _ in range(8):
            count = check_plaquette_coordinates(size, rng)
        print(f"N={size}: {count} selected faces and four free holonomies, 8 exact recoveries")
    check_mass_projection(rng)
