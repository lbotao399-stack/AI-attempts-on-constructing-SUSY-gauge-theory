"""Constants of #612-#614 recomputed."""
from mpmath import mp, mpf, sqrt, pi, log10, findroot, diff
mp.dps = 30
l = 3 * 32 ** 4
n = 4 * l
h = pi / 3
a_h = 2 * h / (pi * sqrt(2 * sqrt(5) * (sqrt(5) + 1)))
K_h = 64 / a_h
a = a_h / (256 * sqrt(l))
C_h = 9 * a_h / (4096 * sqrt(3))
print("l =", l, " n =", n)
print("a_h =", a_h, " h/pi =", h / pi, " ratio =", (h / pi) / a_h)
print("K_h =", K_h, " a =", a, " 1/(4 K_h sqrt l) =", 1 / (4 * K_h * sqrt(l)))
print("l (a K_h)^2 =", l * (a * K_h) ** 2)
g1 = lambda t: 2 * t / (1 + t * t) ** 2
tstar = findroot(lambda t: diff(g1, t), 0.5)
print("argmax g' =", tstar, " 1/sqrt3 =", 1 / sqrt(3), " max g' =", g1(tstar), " 9/(8 sqrt3) =", 9 / (8 * sqrt(3)))
print("9 a sqrt(n)/(32 sqrt3) =", 9 * a * sqrt(n) / (32 * sqrt(3)), " C_h =", C_h)
print("(15/16)/C_h  (max e_a) =", (mpf(15) / 16) / C_h)
print("4/a^2 (threshold on E_mu_a S for d(a)<1 via m_a<=(a^2/4)S) =", 4 / a ** 2)
print("1 + (15/16)/a^2 (Z_c/Z_0 level implying d(a)<=15/16) =", 1 + (mpf(15) / 16) / a ** 2)
print("#612 (10): 64^2 n / a_h^2 =", 64 ** 2 * n / a_h ** 2)
for eps in (mpf('0.5'), mpf('0.1')):
    t1 = (1 - eps) / (a ** 2 * eps)
    lt2 = log10(1 - eps) - 2 * l * log10(a) - log10(l - 1 + eps)
    print("eps=%s: log10 C_eps = %s (branch a^-2: log10 %s)" % (eps, lt2, log10(t1)))
