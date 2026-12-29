"""Values of (4) on the two obstructions of Mixed rows section 5 (units q = 1)."""
from fractions import Fraction as F
from math import sqrt

for s in (F(10), F(1000), F(10) ** 6):
    X, w, d = (s, s / 2), 1 / s ** 2, 1 / s        # inverse heights, weight of the draw, size of f
    A = sum(X)                                     # h_+ = h_- = (1, 1), f = d h_+, w = h_-
    lam = 1 + A * A
    R = [[(X[i] if i == j else 0) - X[i] * X[j] * A / lam for j in (0, 1)] for i in (0, 1)]
    moment = w * lam * sum(x * x for r in R for x in r)
    error = w * lam * d * abs(R[0][1])             # one off-diagonal vacuum component
    marked = w * lam * d * d * A * A / lam         # [Lambda |z|^2], z = f U
    assert error == F(3, 4)
    assert s ** 2 <= moment <= 2 * s ** 2
    assert marked == F(9, 4) / s ** 2
    gR = float(d) * sqrt(sum(float(R[0][j] + R[1][j]) ** 2 for j in (0, 1)))
    V = sqrt(float((X[0] ** 2 + X[1] ** 2) / lam))
    bound = float(w * lam) * sqrt(2) * (gR * (1 + sqrt(2) * V)
            + float(d * A) / sqrt(lam) * sqrt(2) * sqrt(float(moment / (w * lam))))
    assert float(error) <= bound
    print(f'two heights: s={float(s):g} error={error} moment/s^2={float(moment / s ** 2):.6f} bound={bound:.3f}')
for s in (F(10), F(1000)):
    # one compulsory and one positive line on each side, no h rows: R = X = s, tau = 1/s, unit weight
    tau, R = 1 / s, s
    assert tau * R == 1
    print(f'compulsory lines: s={float(s):g} contraction={tau * R} moment={R ** 2}')
