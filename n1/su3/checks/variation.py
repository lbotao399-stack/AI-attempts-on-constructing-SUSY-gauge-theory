"""Paired minors for nonorthogonal rows, including six compulsory slots."""
import numpy as np
from finite import close, spin_j, eye
from occupied import a, wedge

J = np.kron(eye(4), spin_j[:2, :2])
rng = np.random.default_rng(1101)


def vec():
    return (rng.normal(size=8) + 1j*rng.normal(size=8))/4


def frame():
    W = np.zeros((8, 0), complex)
    for _ in range(4):
        x = (eye(8) - W @ W.T.conj()) @ vec()
        x /= np.linalg.norm(x)
        W = np.column_stack([W, x, -J @ x.conj()])
    close(W.conj().T @ W, eye(8))
    return W


def test(plus, rank, signs):
    W = frame()[:, :rank]
    X = a.copy()
    X[:plus] = np.einsum("ij,jab->iba", J[:plus], a)
    rows = []
    for sign in signs:
        v = vec() * ((np.arange(8) < plus) == (sign > 0))
        rows.extend([v, v.conj() @ J])
    F = np.array(rows)
    # One repeated line checks the algebraic dilation as well.
    F[-2:] = F[:2]
    M = np.einsum("ij,jab->iab", F, X)
    T = wedge(W)[None, :]
    for O in M[::-1]:
        T = np.stack([T, T @ O.T], axis=1).reshape(-1, 256)
    t = T[:, 2**plus-1]
    close(t[[i for i in range(len(t)) if i.bit_count() < abs(plus-rank)]], 0)
    n = len(signs)
    P = np.zeros((2,)*n)
    left = np.zeros((3,)*n)
    for i, value in enumerate(t):
        deg = tuple(((i >> (2*k)) & 3).bit_count() for k in range(n))
        left[deg] += abs(value)**2
        if 1 not in deg:
            z = value * np.prod([sg for sg, d in zip(signs, deg) if d])
            close(z.imag, 0)
            assert z.real > -1e-12
            P[tuple(d//2 for d in deg)] = z.real
    assert P.max() > 1e-6
    right = np.zeros_like(left)
    for A in np.ndindex(P.shape):
        right[tuple(slice(j, j+2) for j in A)] += P[A]*P
    close(left, right)


for sign in [1, -1]:
    test(4+2*sign, 4-4*sign, [sign]*3 + [-sign, sign])
for rank in (2,4,6):
    test(4, rank, [1,-1,1,-1,1])
print("5 paired frames with repeated rows, all 1215 squared coefficients incl. rank ±6 OK")
