"""Real AP link backgrounds and independent skew elimination. NumPy only."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]
src = root/"mass_gap_u13_axial_imbalance_20261230"/"check_original.py"
if sha256(src.read_bytes()).hexdigest() != "36c64001bb6c8d8e2a6052fbf1faff8670239ea881bcae5106d5770467151b02":
    raise RuntimeError("unexpected ordered Pfaffian test")
orig = runpy.run_path(str(src))
np, w, C, I, G, P, pf, build, check, compare = (orig[n] for n in
    ("np", "w", "C", "I", "G", "P", "pf", "build", "check", "compare"))
bound, adj, gram = (w[n] for n in ("bound","adj","gram"))
rng = np.random.default_rng(280930)
n = len(I)
orient, opposite = pf(C), pf(-C)
counts = Counter()
g = G.diagonal().real


def frob(a):
    return np.vdot(a,a).real


def profile():
    # Independent per site, chirality and color. The two partners always agree.
    cell = rng.uniform(.08, .95, size=(n//12, 2, 1, 3))
    return np.repeat(cell, 2, axis=2).reshape(-1)


def logamp(D, a):
    return .5*np.linalg.slogdet(I-(1-a[:,None])*(I-D))[1]


def check_pf(D, a, joint):
    A = np.diag(a)
    check("pair", A.T @ C, C @ A)
    L, R = I-P @ A, I-(I-P) @ A
    check("sided", L.T @ C, C @ R)
    check("factor", R @ L, I-A)
    target = pf(C @ (I-L @ (I-D) @ R))
    check("phase", target[0], orient[0])
    check("modulus", target[1], logamp(D,a))
    H = np.diag(np.sqrt(1-a))
    symmetric = pf(C @ (A+H @ D @ H))
    compare("symmetric form", target, symmetric)
    if joint:
        E = np.diag(np.sqrt(a))
        # This joint matrix is valid across all kernel strata.
        B = np.block([[C @ D, E.T],[-E, -C+E @ C @ E.T]])
        compare("border", pf(B), (target[0]*opposite[0],target[1]+opposite[1]))
        counts["joint borders"] += 1


def compare_fields(D, V, a, h, singular):
    # D is the old field, V the comparison field.
    O = I-V
    r = 1-a
    width = np.sqrt(r*h)
    K = r/width
    B = width/r
    new = a+r*h
    M, N = I-r[:,None]*(I-D), I-(1-new[:,None])*O
    W = np.linalg.solve(N, np.diag(width))
    Y = K[:,None]*(D-V)*K[None,:]
    Z = width[:,None]*(O @ W)
    T = I-Z
    S = np.sqrt(a)[:,None]*(O @ W)
    check("weighted difference", width[:,None]*Y*B[None,:],r[:,None]*(D-V))
    check("balance", gram(T)+gram(Z)+2*gram(S), I)
    Q = Y*h[None,:]
    F = (I+Q) @ T + Y @ Z
    check("transport", M @ W, width[:,None]*F)
    check("trace",np.trace(Q),np.dot(r,np.diag(D-V)))
    check("entries",frob(Y), np.sum(np.abs(D-V)**2*(r/h)[:,None]*(r/h)[None,:]))
    remainder = gram(adj(I+Q))+gram(adj(Y))-gram(adj(F))
    check("sum of squares", remainder, gram(adj(I+Q-F @ adj(T)))+
          gram(adj(Y-F @ adj(Z)))+2*gram(adj(F @ adj(S))))
    E = 2*np.trace(Q).real+frob(Q)+frob(Y)
    check("cost", E, frob(I+Q)+frob(Y)-n)
    bound("energy",frob(F)-n,E)
    bound("quadratic",E, np.dot(h,h)+3*frob(Y))
    old = .5*np.linalg.slogdet(M)[1]
    newlog = .5*np.linalg.slogdet(N)[1]
    if not np.isfinite(newlog):
        raise ArithmeticError("singular raised mass")
    if singular:
        bound("singular values", np.linalg.svd(M,compute_uv=False)[-1],1e-10)
        counts["singular starts"] += 1
    else:
        check("det log",old-newlog,.5*np.linalg.slogdet(F)[1])
        bound("Pfaffian expense",old-newlog,E/4)
    capped = a+r*np.minimum(h,.08)
    low = logamp(V,capped)
    bound("monotonicity",low,newlog)
    bound("cap price", newlog-low, .5*np.log(new/capped).sum())
    counts["field pairs"] += 1


def main():
    rows = []
    for axis, angle, noise, nullity in [
            (0, 0., False, 0), (0, 0., True, 0), (0, .3, True, 0),
            (2, .5, False, 0), (0, np.pi/4-.05, True, 0), (2, np.pi/4-.003, False, 0),
            (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        d = build(axis,angle,noise)
        rows.append((d,nullity))
        check("circle",d+adj(d),2*gram(d))
        check("index",np.trace(G @ (I-d)),0.)
        check("zero modes",(np.linalg.svd(d, compute_uv=False) < 1e-10).sum(),nullity)
        for mode in range(6):
            a = profile()
            if mode == 0:
                a *= 0
            elif mode == 1:
                a *= (g == 1.)
            elif mode == 2:
                a *= (g == -1.)
            elif mode == 3:
                a[::12] = a[3::12] = 0.
            elif mode == 4:
                a[::12] = a[3::12] = 1.
            if mode > 2 or not nullity:
                check_pf(d, a, True)
            check_pf(d, a+(1-a)*profile(), mode == 0)
        # The reciprocal switches to the other half of the unitary circle.
        for _ in range(4):
            a = 5.*profile()
            check("reciprocal",logamp(d,a),.5*np.log(a).sum()+logamp(I-d,1/a))
    for D, null in rows:
        for V,_ in rows:
            for mode in range(5):
                a = [np.zeros(n),.14*(g == 1.), .2*(g == -1.), .1*np.ones(n), profile()][mode]
                h = profile()
                if mode == 0:
                    h[:] = .03125
                if mode == 3:
                    h[:] = 1.
                compare_fields(D,V,a,h,null and mode < 3)
    print("PASS",sum(w["stats"].values()),"checks",dict(counts),dict(orig["steps"]))
    print(dict(w["stats"]))
    print("largest scaled equality error %.4g" % max(w["worst"].values()))


if __name__ == "__main__":
    main()
