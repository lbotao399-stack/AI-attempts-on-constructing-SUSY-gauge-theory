"""Product derivative transport in SU(3) with fixed connectors and reversals."""
import numpy as np
from finite import col, adj, eye, close, su3

# Basis orthonormal for -tr(XY)/3.
basis = 1j*np.sqrt(6)*col


def exp(X,t):
    lam,Q = np.linalg.eigh(-1j*X)
    return (Q * np.exp(1j*t*lam)) @ Q.T.conj()


def prod(items):
    P = eye(3)
    for g in items:
        P = P @ g
    return P


V = [su3(2) for _ in range(12)]
G = [v if j%3 else v.T.conj() for j,v in enumerate(V)]
W = prod(G)
for X in basis:
    close(np.trace(X @ X), -3)
    exact = W @ X
    for j in range(11):
        tail = prod(G[j+1:])
        Y = tail @ X @ tail.T.conj()
        close(np.trace(Y @ Y), -3)
        close(prod(G[:j+1]) @ Y @ tail, exact)
        for t in (-.34, .003):
            new = list(G)
            new[j] = G[j] @ exp(Y,t)
            close(prod(new), W @ exp(X,t))
            # For inverse occurrences the physical variation is on the left.
            if not j%3:
                close(new[j], (exp(Y,-t) @ V[j]).T.conj())
    # One free derivative of the Wilson hop has zero colour trace.
    gen = (adj(exp(X,1e-5))-adj(exp(X,-1e-5)))/2e-5
    close(gen + gen.T, 0, 2e-9)
    close(np.trace(gen), 0, 1e-9)
    close(np.trace(gen @ gen), -18, 2e-8)

# Nine Weyl translations in the fundamental representation.
Z = np.diag(np.exp(2j*np.pi*np.arange(3)/3))
S = np.roll(eye(3), 1, axis=0)
draws = [np.linalg.matrix_power(Z,i) @ np.linalg.matrix_power(S,j)
         for i in range(3) for j in range(3)]
close(np.mean([adj(g) for g in draws], axis=0), 0)
print("88 product derivatives, signed inverses, octet trace and exact adjoint average OK")
