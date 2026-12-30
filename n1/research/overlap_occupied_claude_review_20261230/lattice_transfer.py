"""Compressed transfer on a real 3^4 -> 1 cell with random SU(2) links.

Tests the signed-permutation law, gauge covariance and the graph formulas
used in overlap_occupied_stationary_dec24.md sections 2 and 3.
"""
import itertools, math
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "4")                        # small matrices: more threads are slower
import numpy as np

rng = np.random.default_rng(20261229)
L = 3
count = 0


def ok(name, err, tol):
    global count
    if not (err < tol):
        raise SystemExit(f"FAIL {name}: {err:.3e} >= {tol:.1e}")
    count += 1
    print(f"{name:58s} {err:.2e}")


# Euclidean gammas, chiral: gamma_mu = [[0, D],[D^+,0]], Gamma = diag(1,1,-1,-1)
s0 = np.eye(2, dtype=complex)
sig = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]),
       np.diag([1, -1]).astype(complex)]
Ds = [1j*s0]+sig
gam = [np.block([[np.zeros((2, 2)), d], [d.conj().T, np.zeros((2, 2))]]) for d in Ds]
Gam = np.diag([1, 1, -1, -1]).astype(complex)
# J with gamma J = J conj(gamma), J real antisymmetric unitary commuting with Gam
eps = np.array([[0, 1], [-1, 0]], complex)


def find_J():
    for a, b in itertools.product((1, -1, 1j, -1j), repeat=2):
        J = np.block([[a*eps, np.zeros((2, 2))], [np.zeros((2, 2)), b*eps]])
        if all(np.allclose(g@J, J@g.conj()) for g in gam) and np.allclose(J, -J.T):
            return J
    raise SystemExit("no J")


J = find_J()


def su2(scale):
    a = rng.normal(size=3)*scale
    t = np.linalg.norm(a)
    n = a/t
    X = sum(n[i]*sig[i] for i in range(3))
    return math.cos(t)*s0+1j*math.sin(t)*X


def adj(u):
    return np.real(np.array([[np.trace(sig[a]@u@sig[b]@u.conj().T)/2 for b in range(3)]
                             for a in range(3)]))


class Lat:
    """Links on side n: dict (x,mu)->SU(2), from x to x+mu."""
    def __init__(self, n, U):
        self.n, self.U = n, U
        self.sites = list(itertools.product(range(n), repeat=4))
        self.idx = {x: i for i, x in enumerate(self.sites)}

    def step(self, x, mu, s):
        y = list(x)
        y[mu] = (y[mu]+s) % self.n
        return tuple(y)

    def link(self, x, mu, s):
        if s > 0:
            return self.U[x, mu]
        return self.U[self.step(x, mu, -1), mu].conj().T


def random_lat(n, scale):
    return Lat(n, {(x, m): su2(scale) for x in itertools.product(range(n), repeat=4)
                   for m in range(4)})


def wilson(lat):
    """Gamma (D_W - 1), adjoint color, site x color x spin."""
    N = len(lat.sites)
    T = [np.zeros((3*N, 3*N)) for _ in range(4)]
    for x in lat.sites:
        for m in range(4):
            i, j = lat.idx[x], lat.idx[lat.step(x, m, 1)]
            T[m][3*i:3*i+3, 3*j:3*j+3] += adj(lat.U[x, m])
    H = np.kron(-np.eye(3*N), np.eye(4)).astype(complex)
    for m in range(4):
        H += np.kron(np.eye(3*N)-(T[m]+T[m].T)/2, np.eye(4))
        H += np.kron((T[m]-T[m].T)/2, gam[m])
    return np.kron(np.eye(3*N), Gam)@H


def positive(H):
    w, v = np.linalg.eigh(H)
    gap = np.min(np.abs(w))
    vp = v[:, w > 0]
    return vp@vp.conj().T, gap


def column(lat, orders, j=1):
    """S: fine -> one coarse root at 0; centered box, coordinate paths averaged."""
    N = len(lat.sites)
    S = np.zeros((3, 3*N))
    norm = L**2/math.sqrt(L)
    for off in itertools.product((-1, 0, 1), repeat=4):
        for od in orders:
            x, W = (0, 0, 0, 0), s0
            for m in od:
                if off[m]:
                    W = W@lat.link(x, m, off[m])
                    x = lat.step(x, m, off[m])
            S[:, 3*lat.idx[x]:3*lat.idx[x]+3] += adj(W)*norm/(L**4*len(orders))
    return np.kron(S, np.eye(4))


def basis(P):
    w, v = np.linalg.eigh((P+P.conj().T)/2)
    return v[:, w > 0.5]


def transfer(S, P, H, C):
    """(log|det A|, graph Y, ends, M) from rectangular (3)-(6)."""
    nF, nG = P.shape[0], H.shape[0]
    chF = np.kron(np.eye(nF//4), Gam).real
    chG = np.kron(np.eye(nG//4), Gam).real
    pf, pg = np.diag(chF) > 0, np.diag(chG) < 0
    AF = np.vstack([np.eye(nF)[pf], S[pg]])
    AG = np.vstack([S.conj().T[pf]@np.diag((np.diag(chG) > 0)*1.0), np.eye(nG)[pg]])
    B = np.eye(nF)+C
    bp, bh = basis(P), basis(np.eye(nG)-H)
    A = np.hstack([AF@B@bp, AG@bh])
    if A.shape[0] != A.shape[1]:
        raise SystemExit(f"index mismatch {A.shape}")
    sgn, ld = np.linalg.slogdet(A)
    inv = np.linalg.inv(A)
    K, T = bp@inv[:bp.shape[1]], bh@inv[bp.shape[1]:]
    return dict(A=A, log=ld, Y=-T@AG@H, Eh=B@K@AG@H, Epd=T@AF, M=B@K@AF,
                smin=np.linalg.svd(A, compute_uv=False)[-1])


def signed(lat, perm, sgns):
    """Links of the image configuration: site x -> g x, g e_i = sgns[i] e_perm[i]."""
    def g(x):
        y = [0]*4
        for i in range(4):
            y[perm[i]] = (sgns[i]*x[i]) % lat.n
        return tuple(y)
    U = {}
    for x in lat.sites:
        for i in range(4):
            if sgns[i] > 0:
                U[g(x), perm[i]] = lat.U[x, i]
            else:
                U[g(lat.step(x, i, 1)), perm[i]] = lat.U[x, i].conj().T
    return Lat(lat.n, U), g


def spin_lift(perm, sgns):
    """R gamma_i R^+ = sgns[i] gamma_perm[i] * (det sign for the reversal)."""
    det = round(np.linalg.det(np.array([[sgns[i]*(perm[i] == k) for i in range(4)]
                                        for k in range(4)], float)))
    # find R in the 16-dim Clifford algebra by averaging
    X = rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))
    group = [np.eye(4, dtype=complex)]
    img = [np.eye(4, dtype=complex)]
    for i in range(4):
        gi = sgns[i]*gam[perm[i]]
        # proper: R g R^+ = g' ; reversal: R anticommutes with Gamma and maps
        # Gamma*k + i Gamma slash s -> -(same at image), so R g R^+ = +g' still.
        group += [a@gam[i] for a in group]
        img += [a@gi for a in img]
    R = sum(b@X@np.linalg.inv(a) for a, b in zip(group, img))
    R = R/np.sqrt(np.trace(R@R.conj().T).real/4)
    return R, det


orders = list(itertools.permutations(range(4)))
fine = random_lat(3, 0.05)
coarse = random_lat(1, 0.07)
HF, HG = wilson(fine), wilson(coarse)
P, gap = positive(HF)
H, gap2 = positive(HG)
nF, nG = len(HF), len(HG)
JF, JG = np.kron(np.eye(nF//4), J), np.kron(np.eye(nG//4), J)
print("gaps", gap, gap2, "ranks", round(np.trace(P).real), round(np.trace(H).real))
ok("Wilson matrix Hermitian", np.abs(HF-HF.conj().T).max(), 1e-12)
ok("P commutes with J K", np.abs(P@JF-JF@P.conj()).max(), 1e-10)
S = column(fine, orders)
Z = rng.normal(size=(nF, nF))+1j*rng.normal(size=(nF, nF))
Z = (Z+JF@Z.conj()@JF.conj().T)/2
C = (np.eye(nF)-P)@Z@P
C *= 0.3/np.linalg.norm(C, 2)
ok("C respects J K", np.abs(C@JF-JF@C.conj()).max(), 1e-10)
base = transfer(S, P, H, C)
print("log|det A|", base["log"], "smallest singular value", base["smin"])
Y = base["Y"]
ok("Y is particle-hole", np.abs((np.eye(nG)-H)@Y@H-Y).max(), 1e-9)

# gauge covariance: root gauge acts, all other site gauges drop out
g = {x: su2(1.0) for x in fine.sites}
gc = {(0, 0, 0, 0): g[(0, 0, 0, 0)]}
Ug = Lat(3, {(x, m): g[x]@fine.U[x, m]@g[fine.step(x, m, 1)].conj().T for x, m in fine.U})
Uc = Lat(1, {(x, m): gc[x]@coarse.U[x, m]@gc[x].conj().T for x, m in coarse.U})
GF = np.kron(np.block([[adj(g[x]) if x == y else np.zeros((3, 3)) for y in fine.sites]
                       for x in fine.sites]), np.eye(4))
GG = np.kron(adj(gc[0, 0, 0, 0]), np.eye(4))
Pg, Hg = positive(wilson(Ug))[0], positive(wilson(Uc))[0]
ok("projection gauge covariance", np.abs(Pg-GF@P@GF.T).max(), 1e-9)
tg = transfer(column(Ug, orders), Pg, Hg, GF@C@GF.T)
ok("scalar gauge invariance", abs(tg["log"]-base["log"]), 1e-8)
ok("graph gauge covariance", np.abs(tg["Y"]-GG@Y@GG.T).max(), 1e-8)

elements = [((1, 0, 2, 3), (-1, 1, 1, 1)), ((1, 2, 3, 0), (-1, 1, 1, 1)),
            ((0, 1, 2, 3), (-1, 1, 1, 1)), ((1, 0, 2, 3), (1, 1, 1, 1)),
            ((3, 1, 0, 2), (1, -1, -1, -1)), ((0, 1, 2, 3), (-1, -1, -1, 1))]
for perm, sg in elements:
    f2, gmap = signed(fine, perm, sg)
    c2, _ = signed(coarse, perm, sg)
    R, det = spin_lift(perm, sg)
    tag = f"{perm}{sg} det {det:+d}"
    ok(tag+" spin lift unitary", np.abs(R@R.conj().T-np.eye(4)).max(), 1e-10)
    ok(tag+" grading sign", np.abs(R@Gam@R.conj().T-det*Gam).max(), 1e-10)
    Perm = np.zeros((len(fine.sites),)*2)
    for x in fine.sites:
        Perm[fine.idx[gmap(x)], fine.idx[x]] = 1
    RF = np.kron(np.kron(Perm, np.eye(3)), R)
    RG = np.kron(np.eye(3), R)
    P2, H2 = positive(wilson(f2))[0], positive(wilson(c2))[0]
    S2 = column(f2, orders)
    ok(tag+" column", np.abs(S2-RG@S@RF.conj().T).max(), 1e-10)
    if det > 0:
        ok(tag+" band kept", np.abs(P2-RF@P@RF.conj().T).max(), 1e-9)
        C2, Yx = RF@C@RF.conj().T, RG@Y@RG.conj().T
    else:
        ok(tag+" bands exchanged",
           np.abs(P2-(np.eye(nF)-RF@P@RF.conj().T)).max(), 1e-9)
        C2, Yx = -RF@C.conj().T@RF.conj().T, -RG@Y.conj().T@RG.conj().T
    t2 = transfer(S2, P2, H2, C2)
    ok(tag+" scalar", abs(t2["log"]-base["log"]), 1e-8)
    ok(tag+" graph", np.abs(t2["Y"]-Yx).max(), 1e-8)

# one fixed coordinate order instead of the average breaks the law
one = transfer(column(fine, orders[:1]), P, H, C)
f2, _ = signed(fine, (1, 0, 2, 3), (1, 1, 1, 1))
c2, _ = signed(coarse, (1, 0, 2, 3), (1, 1, 1, 1))
R, _ = spin_lift((1, 0, 2, 3), (1, 1, 1, 1))
P2, H2 = positive(wilson(f2))[0], positive(wilson(c2))[0]
_, gmap = signed(fine, (1, 0, 2, 3), (1, 1, 1, 1))
Perm = np.zeros((len(fine.sites),)*2)
for x in fine.sites:
    Perm[fine.idx[gmap(x)], fine.idx[x]] = 1
RF = np.kron(np.kron(Perm, np.eye(3)), R)
two = transfer(column(f2, orders[:1]), P2, H2, -RF@C.conj().T@RF.conj().T)
print("order average omitted, defect", abs(two["log"]-one["log"]))
if abs(two["log"]-one["log"]) < 1e-9:
    raise SystemExit("negative control did not fire")
count += 1

# (8) of rectangular and (2) of stationary: change of an added row
D = rng.normal(size=(nF, nF))+1j*rng.normal(size=(nF, nF))
D = (D+JF@D.conj()@JF.conj().T)/2
D /= np.linalg.norm(D, 2)
h = 1e-5


def disp(z):
    # B -> (1+zD)B, keeping the general matrix B
    keep = np.eye(nF)+C
    return transfer(S, P, H, (np.eye(nF)+z*D)@keep-np.eye(nF))


up, dn = disp(h), disp(-h)
ok("d log lambda = Re Tr M D", abs((up["log"]-dn["log"])/(2*h)
                                  - np.trace(base["M"]@D).real), 1e-6)
ok("d Y = E_p^+ D E_h", np.abs((up["Y"]-dn["Y"])/(2*h)-base["Epd"]@D@base["Eh"]).max(), 1e-6)

print(count, "checks passed")
