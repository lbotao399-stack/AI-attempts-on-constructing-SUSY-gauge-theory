import numpy as np, math
from fractions import Fraction as F
pi = math.pi
# #601: optimizer (2), gate (6),(7); inf over b of (b+1)/(65b-1)
for a in (1e-3, 0.05, 0.3, 0.9):
    t = np.linspace(math.sqrt(a) * (1 + 1e-9), 1 - 1e-12, 2_000_001)
    num = ((1 - t) ** 2 * (1 - a / t ** 2)).max()
    assert abs(num - (1 - a ** (1 / 3)) ** 3) < 1e-9, (a, num)
assert F(1, 194) ** 2 / 8 == F(1, 301088) and 2 * 388 ** 2 == 301088
bs = [3 ** i for i in range(1, 30)]
print("601: min_b (1+a)/(1+aN) =", min(F(b + 1, 65 * b - 1) for b in bs), "> limit 1/65; 1/97 =", 1 / 97)
# exact free gap at (pi/N,0,0,0): d^2 = q/2
for N in (96, 288):
    p0 = pi / N; w = (1 - math.cos(p0)) - 1; R = math.hypot(w, math.sin(p0))
    print(f"601 (4): N={N} d=sqrt((1+w/R)/2)={math.sqrt((1+w/R)/2):.12e} sin(pi/2N)={math.sin(pi/(2*N)):.12e}")
# #602/#605 constants
assert 386 ** 2 == 148996 and 4 * 193 ** 2 == 148996
print("602 inf_b (b+1)/(129b-1) =", float(min(F(b + 1, 129 * b - 1) for b in bs)), ">= 1/193 =", 1 / 193)
th = np.linspace(0, pi, 4_000_001); dens = (2 / pi) * np.sin(th) ** 2
for h in (0.3, pi / 3, pi / 2, 2.5):
    E = np.abs(pi - 2 * th) >= h
    num = np.trapezoid(dens * E, th)
    print(f"605 (7): h={h:.4f} Haar(E_h) num={num:.7f} formula={1-(h+math.sin(h))/pi:.7f}")
print("605 (2): g_{pi/2} =", (pi / 2) / (pi / 2 + 96 * pi), " 1/193 =", 1 / 193, " g_{pi/3} =", (pi/3)/(pi/3+96*pi), "1/289=", 1/289)
# #606 Fourier coefficients (7), tail (8), character identity (9)
h, H = pi / 3, pi / 2
M = 2 ** 20
phi = -pi + 2 * pi * np.arange(M) / M
f = np.clip((np.abs(phi) - h) / (H - h), 0, 1)
coef = np.fft.rfft(f) / M * 2 * np.cos(np.arange(M // 2 + 1) * pi)  # shift phase e^{-i n (-pi)}
an = coef.real
n = np.arange(1, 400)
ex = 2 * (np.cos(n * H) - np.cos(n * h)) / (pi * (H - h) * n ** 2)
print("606 (7): max|a_n num - exact| n<400 =", np.abs(an[1:400] - ex).max(), " a0 num", an[0], "exact", 2 - (H + h) / pi)
for K in (5, 20, 80):
    S = an[0] / 2 + sum(ex[j - 1] * np.cos(j * phi) for j in range(1, K + 1))
    print(f"606 (8): K={K} sup|f-S_K|={np.abs(f-S).max():.3e} bound 4/(pi(H-h)K)={4/(pi*(H-h)*K):.3e}  K*sup={K*np.abs(f-S).max():.3f}")
rng = np.random.default_rng(1)
for _ in range(5):
    v = rng.normal(size=4); v /= np.linalg.norm(v)
    U = np.array([[v[0] + 1j * v[3], v[2] + 1j * v[1]], [-v[2] + 1j * v[1], v[0] - 1j * v[3]]])
    ev = np.linalg.eigvals(U); t0 = abs(np.angle(ev[0]))
    for nn in (1, 2, 7):
        Un = np.linalg.matrix_power(U, nn); tradj = abs(np.trace(Un)) ** 2 - 1
        assert abs(math.cos(nn * (pi - 2 * t0)) - (-1) ** nn / 2 * (tradj - 1)) < 1e-10
print("606 (9): Tr_adj P^n = |Tr P^n|^2-1 identity ok")
# smooth (Gevrey-2) cutoff with the same support properties: tail of sum |a_n|
def step(t):
    t = np.clip(t, 0, 1)
    with np.errstate(divide='ignore', over='ignore'):
        a = np.where(t > 0, np.exp(-1 / np.where(t > 0, t, 1)), 0.0)
        b = np.where(t < 1, np.exp(-1 / np.where(t < 1, 1 - t, 1)), 0.0)
    return a / (a + b)
fs = step((np.abs(phi) - h) / (H - h))
cs = (np.fft.rfft(fs) / M * 2 * np.cos(np.arange(M // 2 + 1) * pi)).real
tail = np.cumsum(np.abs(cs[::-1]))[::-1]  # tail[K] = sum_{n>=K}|a_n|
print("smooth cutoff: a0/2 =", cs[0] / 2, " (Lipschitz a0/2 =", 1 - (H + h) / (2 * pi), ")")
for eps in (1e-2, 1e-3, 1e-4, 1e-6, 1e-8, 1e-10):
    Ks = int(np.argmax(tail[1:] <= eps))  # smallest K with sum_{n>K}|a_n| <= eps
    KL = math.ceil(8 / (pi * (H - h) * eps))
    print(f"  eps={eps:.0e}: smooth K={Ks:6d}   Lipschitz (11) K={KL:.3e}   (log 1/eps)^2={math.log(1/eps)**2:.1f}")
