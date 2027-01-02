"""Reflected complex fundamental paths, signed octet contacts and field order."""
import numpy as np
from finite import C, adj, block, chir, close, eye, gamma, operator, pfaffian, rng, sites, spin_j, su3


def complex_data(*shape):
    return rng.standard_normal(shape) + 1j*rng.standard_normal(shape)


def check():
    U = {(x, mu): su3(.0001) for x in sites for mu in range(4)}
    V = {}
    S = np.zeros_like(C)
    for x in sites:
        z = x[:3] + (1 - x[3],)
        S[block(x), block(z)] = np.kron(-spin_j @ chir @ gamma[3], eye(8))
        for mu in range(3):
            V[x, mu] = U[z, mu]
        V[x, 3] = U[x, 3].conj().T
    D, E = operator(U), operator(V)
    close(E.conj()@S, S@D)
    F = complex_data(12, len(C))/np.sqrt(len(C))
    R = F.conj()@S
    for skew, reflected in [(-C,-C),(-D@C,-E@C)]:
        A, B = F@skew@F.T, R@reflected@R.T
        close(B, -A.conj())
        for k in range(2,13,2):
            close(pfaffian(B[:k,:k][::-1,::-1]), pfaffian(A[:k,:k]).conj())
    for _ in range(40):
        G = [su3(2.) for j in range(8)]
        T = [su3(1.) for j in range(7)]
        J = [G[j] @ t @ G[j+1].conj().T for j,t in enumerate(T)]
        path = np.linalg.multi_dot
        for rep in (lambda x:x, np.conj, adj):
            w = path(list(map(rep,T)))
            close(path(list(map(rep,J))), rep(G[0])@w@rep(G[-1]).conj().T)
            close(path([rep(t.conj().T) for t in T[::-1]]), w.conj().T)
        close(np.linalg.det(G[2]), 1.)
    print("OK | reflected AP equations and pairs through degree 12, 3, conjugate 3 and 8 open lines")


if __name__ == "__main__":
    check()
