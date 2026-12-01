"""Exact fixtures for heat-shift orientation and spin-network coefficients."""
from fractions import Fraction as F
from math import factorial

checks = 0


def claim(condition):
    global checks
    assert condition
    checks += 1


for a in range(0, 9):
    for c in range(1, 9):
        for eps in range(1, c + 1):
            for ti, tj in ((F(1, 2), F(2, 3)), (F(2, 3), F(1, 2))):
                # Negative orientation: multiply by exp(eps*x)
                # in transfer-step units, which equals (tj/ti)**eps.
                claim(ti**a * tj**c == ti**(a+eps) * (tj/ti)**eps * tj**(c-eps))
                # Positive orientation with the long left collar.
                claim(ti**c * tj**a == ti**(c-eps) * (ti/tj)**eps * tj**(a+eps))

def cas(d):
    return F(d*d-1, 4)

for d in range(1, 65):
    for e in (d-1, d+1):
        if e:
            claim(cas(e)-cas(d) == F((e-d)*(d+e), 4))
            claim((cas(e)-cas(d))**2 <= 4*(1+cas(d)))
claim(cas(2)-cas(1) == F(3, 4))
claim((cas(2)-cas(1))**2 == F(9, 16))

# Finite interval Poisson truncation and reflected convolution. Exact
# Toeplitz minors here are fixtures; the analytic proof uses all minors.
for p in (F(1, 9), F(3, 2), F(50)):
    seq = {d: p**d/factorial(d) for d in range(14)}
    conv = {k: sum(seq[d]*seq.get(d-k, 0) for d in seq) for k in range(-13, 14)}
    for d in range(-12, 13):
        claim(conv[d]**2 >= conv[d-1]*conv[d+1])
    for d in range(1, 14):
        claim(conv[d]/conv[1] <= (conv[2]/conv[1])**(d-1))

# Coefficients from fixed-order Bessel, beta^{-1}, after common factor.
b = {d: -F(4*d*d-1, 8) for d in (1, 2)}
claim(b[2]-b[1] == -F(3, 2))
claim(4*(b[2]-b[1]) == -6)
print(f"PASS: {checks} exact one-sided electric-tail checks")
