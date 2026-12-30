"""Exterior algebra test of the rectangular transfer (2)-(8) and of the wave
factor in overlap_occupied_integrand_dec24.md section 1. NumPy only.

Fine space: two sites with two plus and two minus slots each (dimension 8).
Coarse space: one site (dimension 4). The transfer is built only from its
definition: the exterior power of S on excitations of the filled plus state.
"""
import itertools, math, os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "4")
import numpy as np

rng = np.random.default_rng(824)
count = 0


def close(name, a, b, tol=1e-9):
    global count
    e = np.abs(np.asarray(a)-np.asarray(b)).max()
    if not e < tol:
        raise SystemExit(f"FAIL {name}: {e}")
    count += 1


class Fock:
    def __init__(s, d):
        s.d, s.n = d, 1 << d
        s.cr = []
        for i in range(d):
            M = np.zeros((s.n, s.n))
            for b in range(s.n):
                if not b >> i & 1:
                    M[b | 1 << i, b] = (-1)**bin(b & ((1 << i)-1)).count("1")
            s.cr.append(M)

    def up(s, x):
        return sum(c*M for c, M in zip(x, s.cr))

    def dn(s, y):
        return sum(np.conj(c)*M.T for c, M in zip(y, s.cr))

    def wedge(s, cols):
        v = np.zeros(s.n, complex)
        v[0] = 1
        for c in reversed(list(cols.T)):
            v = s.up(c)@v
        return v

    def dgamma(s, M):
        return sum(M[i, j]*s.cr[i]@s.cr[j].T for i in range(s.d) for j in range(s.d))


# slots: site, then plus pair, then minus pair
eps = np.array([[0, 1], [-1, 0]], complex)
def Jm(sites): return np.kron(np.eye(sites), np.kron(np.eye(2), eps))
def plus(sites): return np.tile([True, True, False, False], sites)


Fm, Gm = Fock(8), Fock(4)
pF, pG = plus(2), plus(1)
J8, J4 = Jm(2), Jm(1)


def quat(n, J):
    Z = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    return (Z+J@Z.conj()@J.conj().T)/2


def projection(n, J, rank):
    H = quat(n, J)
    w, v = np.linalg.eigh(H+H.conj().T)
    v = v[:, n-rank:]
    return v@v.conj().T


def filled(P, J, fock):
    """paired wedge: orthonormal pairs (u, J conj(u)) in the range; the phase of each pair is free of choice."""
    w, v = np.linalg.eigh(P)
    R = v[:, w > 0.5]
    out = []
    while R.shape[1]:
        u = R[:, 0]
        ju = J@u.conj()
        out += [u, ju]
        Q = np.stack(out, 1)
        R = R-Q@(Q.conj().T@R)
        U, s, _ = np.linalg.svd(R, full_matrices=False)
        R = U[:, s > 1e-8]
    return fock.wedge(np.stack(out, 1)), np.stack(out, 1)


def omega(fock, p):
    return fock.wedge(np.eye(fock.d)[:, p])


OF, OG = omega(Fm, pF), omega(Gm, pG)


def excitation(fock, p, i):
    return fock.cr[i].T if p[i] else fock.cr[i]


def transfer_matrix(S, z=0.0):
    """C on the whole fine Fock space from chain (2), with S -> e^{z/2} S."""
    S = np.exp(z/2)*S
    C = np.zeros((Gm.n, Fm.n), complex)
    # images of single excitations; S is real and preserves the spin label
    img = [sum(S[a, i]*excitation(Gm, pG, a) for a in range(4)) for i in range(8)]
    for r in range(9):
        for w in itertools.combinations(range(8), r):
            f, g = OF, OG
            for i in reversed(w):
                f = excitation(Fm, pF, i)@f
                g = img[i]@g
            C += np.outer(g, f.conj())
    return C


def degree(fock, p):
    """number of excitations as a diagonal"""
    return np.array([sum((not (b >> i & 1)) if p[i] else (b >> i & 1) for i in range(fock.d))
                     for b in range(fock.n)])


for trial in range(6):
    s = rng.normal(size=(1, 2))
    S = np.kron(s, np.eye(4))
    P, H = projection(8, J8, 4), projection(4, J4, 2)
    Cg = 0.4*(np.eye(8)-P)@quat(8, J8)@P
    B = np.eye(8)+Cg
    psiP, frP = filled(P, J8, Fm)
    psiH, frH = filled(H, J4, Gm)
    v = Fm.wedge(B@frP)
    T = transfer_matrix(S)
    close("the bra is kept", OG.conj()@T, OF.conj())
    for i in range(4):
        x = np.eye(4)[i]
        if pG[i]:
            close("creation rule", Gm.up(x)@T, T@Fm.up(S.T@x))
        else:
            close("removal rule", Gm.dn(x)@T, T@Fm.dn(S.T@x))
    AF = np.vstack([np.eye(8)[pF], S[~pG]])
    AG = np.vstack([S.T[pF]@np.diag(pG*1.0), np.eye(4)[~pG]])
    _, frE = filled(np.eye(4)-H, J4, Gm)
    A = np.hstack([AF@B@frP, AG@frE])
    inv = np.linalg.inv(A)
    K, Tr = frP@inv[:4], frE@inv[4:]
    Y = -Tr@AG@H
    lam = np.vdot(psiH, T@v)
    close("(4) modulus", abs(lam), abs(np.linalg.det(A)))
    out = Gm.wedge((np.eye(4)+Y)@frH)
    close("(5) scalar and graph", T@v, lam*out)
    M, Eh, Epd = B@K@AF, B@K@AG@H, Tr@AF
    for _ in range(3):
        x, y = (rng.normal(size=8)+1j*rng.normal(size=8) for _ in range(2))
        up, dn = Gm.up(Epd@x), Gm.dn(Eh.conj().T@y)
        close("(7) one creation", T@(Fm.up(x)@v), lam*up@out)
        close("(7) one removal", T@(Fm.dn(y)@v), lam*dn@out)
        close("(7) pair a+ a", T@(Fm.up(x)@Fm.dn(y)@v), lam*((y.conj()@M@x)*out+up@dn@out))
        close("(7) pair a a+", T@(Fm.dn(y)@Fm.up(x)@v), lam*((y.conj()@(x-M@x))*out+dn@up@out))
    # wave: e^{z n/2} after the transfer, e^{z dim G+/2} wedge e^{-zA}, and S -> e^{z/2} S
    for z in (0.3, -0.2+0.15j):
        n = degree(Gm, pG)
        Tz = transfer_matrix(S, z)
        close("wave as a rescaled column", np.exp(z*n/2)[:, None]*T, Tz)
        lin = np.array([sum((0.5 if pG[i] else -0.5) for i in range(4) if b >> i & 1) for b in range(16)])
        close("wave as an exterior power", np.exp(z*pG.sum()/2)*np.exp(-z*lin), np.exp(z*n/2))
        # holomorphic continuation: the scalar uses both columns times e^{z/2}, no conjugate
        q = np.exp(z/2)
        AFz = np.vstack([np.eye(8)[pF], q*S[~pG]])
        AGz = np.vstack([q*S.T[pF]@np.diag(pG*1.0), np.eye(4)[~pG]])
        Az = np.hstack([AFz@B@frP, AGz@frE])
        lz = np.vdot(psiH, Tz@v)
        close("wave in the scalar", lz/lam, np.linalg.det(Az)/np.linalg.det(A))
        iz = np.linalg.inv(Az)
        Yz = -frE@iz[4:]@AGz@H
        close("wave in the graph", Tz@v, lz*Gm.wedge((np.eye(4)+Yz)@frH))
        # Integrand (1) with no incoming word: v_s times e^{D_z}
        Cs = 0.3*(np.eye(4)-H)@quat(4, J4)@H
        vs = Gm.wedge((np.eye(4)+Cs)@frH)
        G = Gm.dgamma(Yz-Cs)
        E = np.eye(16)+G+G@G/2+G@G@G/6
        close("(1) exponential of the graph difference", lz*E@vs, Tz@v)
        close("graph difference is nilpotent on two holes", G@G@G@vs, 0*vs)

# reality and sign of (4): pairs (u, J conj u) give one orientation for all fields
signs = set()
for trial in range(40):
    S = np.kron(rng.normal(size=(1, 2)), np.eye(4))
    P, H = projection(8, J8, 4), projection(4, J4, 2)
    psiP, _ = filled(P, J8, Fm)
    psiH, _ = filled(H, J4, Gm)
    lam = np.vdot(psiH, transfer_matrix(S)@psiP)
    close("(4) is real", lam.imag, 0, 1e-9)
    signs.add(int(np.sign(lam.real)))
if len(signs) != 1:
    raise SystemExit(f"both signs occur {signs}")
count += 1
# impossible ranks give zero
P, H = projection(8, J8, 6), projection(4, J4, 2)
close("(4) vanishes for a rank mismatch", np.vdot(filled(H, J4, Gm)[0],
      transfer_matrix(S)@filled(P, J8, Fm)[0]), 0)
print(count, "checks passed")
