import numpy as np

O = np.zeros((2, 2))
I = np.eye(2)
epsilon = np.array([[0, 1], [-1, 0]])
gamma0 = np.block([[I, O], [O, -I]])
pauli = [np.array([[0, 1], [1, 0]]), -1j * epsilon, np.diag([1, -1])]
gamma = [gamma0] + [
    np.block([[O, -1j * sigma], [1j * sigma, O]]) for sigma in pauli
]
C = np.block([[O, epsilon], [epsilon, O]])
gamma5 = gamma[0] @ gamma[1] @ gamma[2] @ gamma[3]
pin = [1j * gamma5 @ gm for gm in gamma]

# T=I on one even scalar plus two odd spin states. Gauge acts trivially.
basis = np.eye(3, dtype=int)
creation = [np.outer(basis[:, i + 1], basis[:, 0]) for i in range(2)]
epsilon_ann = [
    sum(epsilon[j, i] * np.outer(basis[:, 0], basis[:, j + 1]) for j in range(2))
    for i in range(2)
]
B = np.array(creation + epsilon_ann)
E = 2 * B
assert np.array_equal(B.transpose(0, 2, 1), np.einsum("ij,jkl->ikl", -C @ gamma0, B))
assert np.array_equal(E.transpose(0, 2, 1), np.einsum("ij,jkl->ikl", -C @ gamma0, E))
G = np.array([[np.trace(a @ b) for b in B] for a in E])
for i, S in enumerate(pin):
    assert np.array_equal(S.T @ C @ S, C)
    for j, gm in enumerate(gamma):
        assert np.array_equal(S @ gm @ S.conj().T, (-1 if i == j else 1) * gm)
    assert np.array_equal(S @ G @ S.T, (-1 if i == 0 else 1) * G)
assert tuple(np.sum(K * G) for K in (C, C @ gamma0)) == (0, -8)
print("PASS: four Pin reflections and OS adjoint; AP E-B stationary raw (C,Cgamma0)=(0,-8), Z=3")

