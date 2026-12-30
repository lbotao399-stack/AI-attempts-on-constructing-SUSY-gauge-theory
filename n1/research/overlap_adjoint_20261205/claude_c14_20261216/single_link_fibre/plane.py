# Zero set of f_e on the fibre for J5(alpha): v_1, v_2 (two smallest quartet values of D*D) at z = s*u for unit u in the (e2,e3) plane.
# Reuses the operator set-up of sl.py (same directory). Usage: python3 plane.py DIMS alpha
import sys
dims_arg, alpha_arg = sys.argv[1], sys.argv[2]
sys.argv = ["sl.py", dims_arg, "j5", alpha_arg, "0", "1", "0.008333", "1", "6", "8", "6"]
src = open("sl.py").read().split("tag = ")[0]
exec(src)
print(f"## plane.py {dims_arg} J5(alpha={alpha_arg}), link e = ({esite},{emu}), n={n}")
for s in [0.002, 0.004, 0.008]:
    for ang in [0, 30, 60, 90]:
        u = np.array([0, np.cos(np.radians(ang)), np.sin(np.radians(ang))])
        H = Hof(ex(s * u) @ U0); H = 0.5 * (H + H.conj().T)
        w, W = np.linalg.eigh(H); S = (W * np.sign(w)) @ W.conj().T
        D = 0.5 * (np.eye(n) + G5[:, None] * S); v = np.linalg.eigvalsh(D.conj().T @ D)
        print(f"  s={s:.3f} angle(e2->e3)={ang:2d}deg: v[0..11] grouped by 4: {v[0]:.3e} {v[3]:.3e} | {v[4]:.3e} {v[7]:.3e} | {v[8]:.3e} {v[11]:.3e}")
    u = np.array([1.0, 0, 0]); H = Hof(ex(s * u) @ U0); H = 0.5 * (H + H.conj().T)
    w, W = np.linalg.eigh(H); S = (W * np.sign(w)) @ W.conj().T
    D = 0.5 * (np.eye(n) + G5[:, None] * S); v = np.linalg.eigvalsh(D.conj().T @ D)
    print(f"  s={s:.3f} direction e1:           v[0..11] grouped by 4: {v[0]:.3e} {v[3]:.3e} | {v[4]:.3e} {v[7]:.3e} | {v[8]:.3e} {v[11]:.3e}")
# transverse vanishing order at plane points off z=0: log f along z = (s, c, 0)
for c in [0.0, 0.004]:
    lf = []
    for s in [0.001, 0.002, 0.004]:
        H = Hof(ex(np.array([s, c, 0.0])) @ U0); H = 0.5 * (H + H.conj().T)
        w, W = np.linalg.eigh(H); S = (W * np.sign(w)) @ W.conj().T
        D = 0.5 * (np.eye(n) + G5[:, None] * S); lf.append(0.5 * np.linalg.slogdet(D)[1])
    print(f"  line z=(s,{c},0): log f(2s)-log f(s) at s=0.001,0.002: {lf[1]-lf[0]:.4f}, {lf[2]-lf[1]:.4f}  (order q => q log 2 = {np.log(2):.4f} q)")
