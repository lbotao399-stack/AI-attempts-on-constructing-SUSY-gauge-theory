"""Direct lattice test of overlap_occupied_screening_dec24.md (6) at M = 1.

The potential X cos(k.x) in direction 1 is Abelian, so the adjoint splits into
charges 0, 2, -2. The wave depends on one axis only and the other three momenta
are conserved. No formula of the note is used except the definition (1).
Optional arguments are the lattice sides; side 24 takes some minutes.
"""
import itertools, math, sys
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "4")                        # small matrices: more threads are slower
import numpy as np

s0 = np.eye(2, dtype=complex)
sig = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]),
       np.diag([1, -1]).astype(complex)]
Z2 = np.zeros((2, 2))
gam = [np.block([[Z2, d], [d.conj().T, Z2]]) for d in [1j*s0]+sig]
Gam = np.diag([1, 1, -1, -1]).astype(complex)
e4 = np.eye(4)


def value(n, axis, eps):
    """-(1/2) log det of the plus Gram matrix, one charge, wave along `axis`."""
    x = np.arange(n)
    th = 2*eps*np.cos(2*np.pi*x/n)                       # charge two times X cos
    mom = lambda m: 2*np.pi*(np.arange(n)+(0.5 if m == 0 else 0))/n   # time is antiperiodic
    T = np.zeros((n, n), complex)                         # hop along the wave axis
    for i in range(n):
        T[i, (i+1) % n] = -1 if (axis == 0 and i == n-1) else 1
    others = [m for m in range(4) if m != axis]
    base = np.zeros((4*n, 4*n), complex)
    if axis == 1:                                         # the potential sits on the hop itself
        T = np.exp(1j*th)[:, None]*T
    base += np.kron(np.eye(n)-(T+T.conj().T)/2, e4)+np.kron((T-T.conj().T)/2, gam[axis])
    base -= np.eye(4*n)
    total = 0.0
    sym = [m for m in others if m in (2, 3)]
    half = {m: [(k, (1 if j in (0, n//2) else 2)) for j, k in enumerate(mom(m)) if j <= n//2] for m in sym}
    rest = [m for m in others if m not in (2, 3)]
    lists = [half[m] for m in sym]+[[(k, 1) for k in mom(m)] for m in rest]
    order = sym+rest
    plus = np.kron(np.ones(n), [1, 1, 0, 0]) > 0
    G = np.kron(np.eye(n), Gam)
    batch, wt = [], []

    def flush():
        nonlocal total, batch, wt
        if not batch:
            return
        w, v = np.linalg.eigh(np.array(batch))
        # plus block of the projector onto w > 0
        vp = v[:, plus, :]
        P = np.einsum("bik,bk,bjk->bij", vp, (w > 0)*1.0, vp.conj(), optimize=True)
        total += float(np.dot(wt, np.linalg.slogdet(P)[1]))
        batch, wt = [], []

    for combo in itertools.product(*lists):
        H, weight = base.copy(), 1
        for m, (k, c) in zip(order, combo):
            ang = k+(th if m == 1 else 0*th)
            H += np.kron(np.diag(1-np.cos(ang)), e4)+np.kron(np.diag(1j*np.sin(ang)), gam[m])
            weight *= c
        batch.append(G@H)
        wt.append(weight)
        if len(batch) == 64:
            flush()
    flush()
    return -0.5*total


def response(n, axis):
    eps = 0.02
    f0, f1, f2 = (value(n, axis, e) for e in (0.0, eps, 2*eps))
    hess = (16*(f1-f0)-(f2-f0))/(6*eps**2)                # fourth order, even function
    q = 2*np.pi/n
    return 2*2*hess/(n**4*q*q)                            # two phases, two charged states


target = 2/(3*math.pi**2)
sizes = [int(a) for a in sys.argv[1:]] or [4, 6, 8, 12]
J = {}
for n in sizes:
    lon = response(n, 1)
    J[n] = response(n, 0)
    print(f"n {n:3d}  J {J[n]:.6f}  J - (2/3pi^2) log n {J[n]-target*math.log(n):.6f}  longitudinal {lon:.1e}", flush=True)
    if abs(lon) > 1e-4:
        raise SystemExit("longitudinal response is not zero")
ns = sorted(J)
for a, b in zip(ns, ns[1:]):
    print(f"slope {a}-{b}: {(J[b]-J[a])/math.log(b/a):.5f}  expected {target:.5f}")
last = (J[ns[-1]]-J[ns[-2]])/math.log(ns[-1]/ns[-2])
if abs(last/target-1) > 0.12:
    raise SystemExit("slope is off")
print(len(ns)+1, "checks passed")          # one longitudinal test per side, one slope
