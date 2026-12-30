# second_order.md toys: U(1) charge 1, d = 2 or 4, Wilson kernel H0 = -1 + sum_i (lap_i + g_i diff_i), seam sign in last direction,
# overlap D = (1 + V_pol)/2, V_pol = H0 S^{-1}.  Checks: S^2 - 1 = P + R_A + R_B1 + K; chirality parities; Lemma PG (Pauli-gauge);
# R_A bound; operator form (F2-op); trace form on low modes with three gauges (given / Landau / axial).
# usage: f2toy.py d L model amp seed     models: noise (iid angles), smooth (filtered noise, rms amp), flux:m (m quanta in plane 01; d=4 also 23), lump:m:r (+ smooth amp)
import sys, numpy as np, itertools, functools
print = functools.partial(print, flush=True)
d, L = int(sys.argv[1]), int(sys.argv[2]); model = sys.argv[3]; amp = float(sys.argv[4]); seed = int(sys.argv[5])
rng = np.random.default_rng(seed); V = L ** d; ns = 2 if d == 2 else 4; N = V * ns
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]], complex); s3 = np.diag([1., -1.]).astype(complex); I2 = np.eye(2)
if d == 2: gam = [s1, s2]; g5 = s3
else: gam = [np.kron(s1, s) for s in (s1, s2, s3)] + [np.kron(s2, I2)]; g5 = np.kron(s3, I2)
Is = np.eye(ns); Xc = np.array(np.meshgrid(*[np.arange(L)] * d, indexing='ij'))
def smooth_noise(a):
    th = rng.standard_normal((d,) + (L,) * d); k = np.fft.fftfreq(L) * 2 * np.pi
    K = np.meshgrid(*[k] * d, indexing='ij'); f = np.exp(-sum(4 * np.sin(Kk / 2) ** 2 for Kk in K) * 4.0)
    th = np.real(np.fft.ifftn(np.fft.fftn(th, axes=tuple(range(1, d + 1))) * f, axes=tuple(range(1, d + 1))))
    return th * a / max(th.std(), 1e-300)
A = np.zeros((d,) + (L,) * d)
if model == 'noise': A = rng.uniform(-amp, amp, A.shape)
elif model == 'smooth': A = smooth_noise(amp)
elif model.startswith('flux'):
    m = int(model.split(':')[1]); planes = [(0, 1)] if d == 2 else [(0, 1), (2, 3)]
    for (a, b) in planes:
        bb = 2 * np.pi * m / L ** 2; A[a] += -bb * Xc[b]; A[b] += np.where(Xc[b] == L - 1, bb * L * Xc[a], 0.0)
    if amp > 0: A += smooth_noise(amp)
elif model.startswith('lump'):
    _, m, r = model.split(':'); m, r = int(m), int(r); f = np.zeros((L,) * 2); c = L // 2 - r // 2; f[c:c + r, c:c + r] = 2 * np.pi * m / r ** 2
    A0 = -np.concatenate([np.zeros((L, 1)), np.cumsum(f, 1)[:, :-1]], 1); A1 = np.zeros((L, L)); A1[:, L - 1] = np.concatenate([[0.], np.cumsum(f.sum(1))[:-1]])
    A[0] += A0.reshape((L, L) + (1,) * (d - 2)); A[1] += A1.reshape((L, L) + (1,) * (d - 2))
    if amp > 0: A += smooth_noise(amp)
elif model == 'free': pass
else: raise ValueError(model)
Gr = rng.uniform(0, 2 * np.pi, (L,) * d)   # random gauge transformation (the 'given' gauge is therefore rough)
U = np.stack([np.exp(1j * (Gr + A[mu] - np.roll(Gr, -1, mu))) for mu in range(d)])
idx = np.ravel_multi_index(tuple(Xc.reshape(d, -1)), (L,) * d)
seam = np.where(Xc[d - 1] == L - 1, -1.0, 1.0)
def Tm(mu, Uf):
    M = np.zeros((V, V), complex); Y = Xc.copy(); Y[mu] = (Y[mu] + 1) % L
    j = np.ravel_multi_index(tuple(Y.reshape(d, -1)), (L,) * d); ph = Uf[mu].ravel().copy()
    if mu == d - 1: ph = ph * seam.ravel()
    M[idx, j] = ph; return M
def plaqs(Uf):
    out = {}
    for a, b in itertools.combinations(range(d), 2):
        out[(a, b)] = Uf[a] * np.roll(Uf[b], -1, a) * np.conj(np.roll(Uf[a], -1, b)) * np.conj(Uf[b])
    return out
Pl = plaqs(U)
vm = np.zeros((L,) * d); w = np.zeros((L,) * d)
for (a, b), P in Pl.items():
    om = np.abs(1 - P)
    for sh in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        o = np.roll(np.roll(om, sh[0], a), sh[1], b); vm = np.maximum(vm, o); w += o
# m(x) = max chord of faces with a vertex within graph distance 4 of x  (LMC (J3) radius)
m = vm.copy()
for _ in range(4):
    mm = m.copy()
    for mu in range(d): mm = np.maximum(mm, np.maximum(np.roll(m, 1, mu), np.roll(m, -1, mu)))
    m = mm
Wc = 30.0 if d == 4 else 5.0; cd = 2 * 2 * (2 * d - 1); cA = np.sqrt(14.0) if d == 4 else 1.0; c0 = 3 - 2 * np.sqrt(2)
kr = lambda M, S_: np.kron(M, S_)
def ops(Uf):
    Ts = [Tm(mu, Uf) for mu in range(d)]; Iv = np.eye(V)
    lap = [Iv - (T + T.conj().T) / 2 for T in Ts]; dif = [(T - T.conj().T) / 2 for T in Ts]; B = [Iv - T for T in Ts]
    return Ts, lap, dif, B
Ts, lap, dif, B = ops(U)
H0 = -np.eye(N, dtype=complex); Lp = np.zeros((N, N), complex)
for i in range(d): H0 += kr(lap[i], Is) + kr(dif[i], gam[i]); Lp += kr(2 * lap[i], Is)     # Lp = -Delta = 2L
Ch = kr(np.eye(V), g5); H = Ch @ H0; H = (H + H.conj().T) / 2
e, v = np.linalg.eigh(H); S = (v * np.abs(e)) @ v.conj().T; sg = np.where(e >= 0, 1.0, -1.0)
D = 0.5 * (np.eye(N) + Ch @ ((v * sg) @ v.conj().T)); del v
DD = D.conj().T @ D; DD = (DD + DD.conj().T) / 2
P = np.zeros((V, V), complex); RA = np.zeros((V, V), complex); RB1 = np.zeros((N, N), complex); K = np.zeros((N, N), complex)
for i, j in itertools.combinations(range(d), 2):
    P += B[i].conj().T @ lap[j] @ B[i]
    Bij = B[i] @ lap[j] - lap[j] @ B[i]; X = 0.5 * B[i].conj().T @ Bij; RA += X + X.conj().T
    RB1 += kr(lap[i] @ dif[j] - dif[j] @ lap[i], gam[j]) + kr(lap[j] @ dif[i] - dif[i] @ lap[j], gam[i])
    K -= kr(dif[i] @ dif[j] - dif[j] @ dif[i], gam[i] @ gam[j])
R = kr(RA, Is) + RB1 + K
idres = np.abs(S @ S - np.eye(N) - kr(P, Is) - R).max()
par = [np.abs(Ch @ X @ Ch - s * X).max() for X, s in ((kr(RA, Is), 1), (RB1, -1), (K, 1))]
mv = np.repeat(m.ravel(), ns); M2 = np.diag(mv ** 2)
def lmin(X): return np.linalg.eigvalsh((X + X.conj().T) / 2).min()
print('d=%d L=%d model=%s amp=%g seed=%d: max chord=%.4g  max m=%.4g  W=%g*max m=%.4g (admitted iff <=1/2)  |S|=%.4f  index=%d' % (
    d, L, model, amp, seed, vm.max(), m.max(), Wc, Wc * m.max(), np.abs(e).max(), int(round(np.trace(Ch @ (np.eye(N) - D)).real))))
print('identity S^2-1 = P+R_A+R_B1+K residual %.2e; chi-parities (R_A even, R_B1 odd, K even) residuals %.1e %.1e %.1e' % ((idres,) + tuple(par)))
print('lambda_min(1+R) = %.4f; lambda_min(W - R), lambda_min(W + R) = %.4f, %.4f; lambda_min(W^2 - R^2) = %.4f' % (
    lmin(np.eye(N) + R), lmin(Wc * np.diag(mv) - R), lmin(Wc * np.diag(mv) + R), lmin(Wc ** 2 * M2 - R @ R)))
# ---- gauges
def landau(Uf, g0, sweeps=3000):
    # relaxation (checkerboard) from the axial phases g0 (no gauge vortices in the start)
    g = g0.copy(); par_ = (Xc.sum(0) % 2)
    for it in range(sweeps):
        for p in (0, 1):
            z = np.zeros((L,) * d, complex)
            for mu in range(d):
                z += Uf[mu] * np.exp(-1j * np.roll(g, -1, mu)) + np.conj(np.roll(Uf[mu], 1, mu)) * np.exp(-1j * np.roll(g, 1, mu))
            gn = -np.angle(z); g = np.where(par_ == p, gn, g)
    return np.stack([np.exp(1j * (g + np.angle(Uf[mu]) - np.roll(g, -1, mu))) for mu in range(d)])
def axial(Uf):
    # ph(x) = phase of the link product along c_x = e_0^{x_0} e_1^{x_1} ... from the origin; U^g_b = hol(0 -> x -> x+mu -> 0)
    ph = np.zeros((L,) * d)
    for mu in range(d):
        for k in range(1, L):
            cur = [slice(None)] * d; prv = [slice(None)] * d; cur[mu] = k; prv[mu] = k - 1
            for nu in range(mu + 1, d): cur[nu] = 0; prv[nu] = 0
            ph[tuple(cur)] = ph[tuple(prv)] + np.angle(Uf[mu][tuple(prv)])
    return np.stack([np.exp(1j * (ph + np.angle(Uf[mu]) - np.roll(ph, -1, mu))) for mu in range(d)]), ph
def A2(Ug):
    a = np.zeros((L,) * d)
    for mu in range(d):
        c2 = np.abs(1 - Ug[mu]) ** 2; a += c2 + np.roll(c2, 1, mu)
    return a
Uax, phax = axial(U)
gauges = {'given': U, 'landau': landau(U, phax), 'axial': Uax}
# sanity: gauge-transformed plaquettes equal
for nm, Ug in gauges.items():
    Pg = plaqs(Ug); dev = max(np.abs(Pg[k] - Pl[k]).max() for k in Pl)
    a2 = A2(Ug); print('gauge %-6s: plaquette invariance %.1e  A_g^2: mean %.4g max %.4g' % (nm, dev, a2.mean(), a2.max()))
A2v = {nm: np.repeat(A2(Ug).ravel(), ns) for nm, Ug in gauges.items()}
# ---- Lemma PG: lambda_min(eta(-Delta) + (2+8/eta) A_g^2 +- K) >= 0 ; R_A bound: eta(-Delta) + cA^2/(4 eta) m^2 +- R_A >= 0
for eta in (0.1, 0.5):
    s = 'eta=%.1f  PG: ' % eta
    for nm in gauges:
        Q = eta * Lp + (2 + 8 / eta) * np.diag(A2v[nm]); s += '%s %.3g/%.3g  ' % (nm, lmin(Q + K), lmin(Q - K))
    Q = eta * Lp + cA ** 2 / (4 * eta) * M2; s += '| R_A: %.3g/%.3g' % (lmin(Q + kr(RA, Is)), lmin(Q - kr(RA, Is)))
    print(s)
# ---- operator chain: -Delta <= cd D*D - R_A - K + c0 (R^2 + chi R^2 chi)  (admitted fields), then (F2-op) with PG in Landau gauge
X0 = cd * DD - kr(RA, Is) - K + c0 * (R @ R + Ch @ R @ R @ Ch) - Lp
print('lambda_min(cd D*D - R_A - K + c0(R^2 + chi R^2 chi) - (-Delta)) = %.4g   (cd=%d)' % (lmin(X0), cd))
for e1, e2 in ((0.25, 0.25), (0.1, 0.4)):
    C1 = cA ** 2 / (4 * e1) + 2 * c0 * Wc ** 2
    s = '(F2-op) eta1=%.2f eta2=%.2f C1=%.1f: lambda_min(cd D*D + C1 m^2 + (2+8/eta2) A_g^2 - (1-eta1-eta2)(-Delta)) = ' % (e1, e2, C1)
    for nm in gauges: s += '%s %.3g  ' % (nm, lmin(cd * DD + C1 * M2 + (2 + 8 / e2) * np.diag(A2v[nm]) - (1 - e1 - e2) * Lp))
    print(s)
# ---- trace form on low modes
ed, vd = np.linalg.eigh(DD); ed = np.clip(ed, 0, None)
for t in (0.05, 0.1, 0.2, 0.3, 0.4, 0.45):
    sel = ed <= t * t + 1e-12; k = int(sel.sum())
    if k == 0: continue
    Psi = vd[:, sel]; rho = (np.abs(Psi) ** 2).sum(1)
    trL = np.real(np.einsum('ik,ik->', Psi.conj(), Lp @ Psi)); trDD = ed[sel].sum()
    G = 1 - 2 * ed[sel]
    KG = np.real(np.einsum('ik,ik,k->', Psi.conj(), K @ Psi, G)); RAG = np.real(np.einsum('ik,ik,k->', Psi.conj(), kr(RA, Is) @ Psi, G))
    s = 't=%.2f k=%d: <-Delta>=%.4g 4<D*D>=%.4g off=%.3g | -<K>_G=%.3g -<R_A>_G=%.3g | <m^2>_rho=%.3g | <A_g^2>_rho:' % (
        t, k, trL / k, 4 * trDD / k, (trL - 4 * trDD) / k, -KG / k, -RAG / k, (rho * mv ** 2).sum() / k)
    for nm in gauges: s += ' %s %.3g' % (nm, (rho * A2v[nm]).sum() / k)
    print(s)
