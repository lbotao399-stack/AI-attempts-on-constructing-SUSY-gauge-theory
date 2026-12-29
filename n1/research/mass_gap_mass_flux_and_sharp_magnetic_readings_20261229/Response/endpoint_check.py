"""Exact scalar checks for the review. No matrix or Lean invocation."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

t, r = F(1, 1024), F(1, 20000)
c0, c1 = F(7071, 10000), F(7072, 10000)
assert c0**2 < F(1, 2) < c1**2
assert (F(63, 100) + F(3, 64))**2 < F(11, 24) < (F(2, 3) + F(3, 64))**2
assert F(2, 3) - F(3, 64) - F(1, 64) == F(29, 48)
assert F(3, 5)*(1 + 6*t) < F(29, 48)
v0 = F(9574, 10000)
assert v0**2 < F(11, 12)
assert (c0 - 6*t)*v0 - F(1, 32) > F(16, 25)*(1 + 18*t*t)
e = 6*t + 2*r + 18*t*t
assert F(701, 1000) < c0-e and c1+e < F(714, 1000)
assert (1 + 18*t*t) / (1 - t*t) < F(1000019, 1000000)
print("PASS 61 and 78 rounding, shifts and relative width")

# Lower shift envelope f(t)=384t^2/(1-12t), derivative <1 throughout.
assert 768*t/(1-12*t)**2 < 1
f = 384*t*t/(1-12*t)
assert f == t*F(96, 253)
d = (t-5*f/12)/(F(1, 2)-t+f/2)
assert d == F(213, 129331)
assert (1-d*d)*F("1.00000136")**2 > 1
print("PASS measured endpoint ratio below 1.00000136")
assert 1+(1+d)**2 < F(9, 4)
assert (t-f)/(F(1, 2)-t+f) == F(157, 129379) < F(1214, 10**6)
assert F(8, 3)**3 > 16
q = F(1, 16**256)
v1 = 1 + F(1, 10**300)
assert (1+2*q/(1-q))**2 < v1
# Square bounds in the spectral estimate, with only rational arithmetic.
c0, c1 = F(70710678, 10**8), F(70710679, 10**8)
assert c0**2 < F(1, 2) < c1**2
s0 = F(99999864, 10**8)
assert 0 < s0 and s0**2 < 1-d*d
for loss, lo, hi in [(F(1, 32), F("0.67469"), F("0.73953")),
                     (r, F("0.70589"), F("0.70833"))]:
    assert c0*(s0-d)-loss > lo
    assert c1*v1*(1+d/s0)+loss/s0 < hi
    print("PASS angular interval", lo, hi)
d = F(1214, 10**6)
u = F(1, 10**8)
h = 2*d*d+u
low, high = F("0.7071046"), F("0.7071095")
assert (low+u)**2 < F(1, 2)-h
s0 = 1-d*d/2-d**4
assert s0**2 <= 1-d*d and high*s0 > u
assert v1**2*(F(1, 2)+h) < (high*s0-u)**2
print("PASS charged interval", low, high)

# Exact equality and strict separation of the two endpoint controls.
# x=1/4096^2, k=1/36, h=x/2. These are abstract data.
x, k = F(1, 4096**2), F(1, 36)
a, h = 1-x, x/2
q2 = a*a*h/(1-h)
assert 0 < q2 < a*x
z = q2/a
for y in (k, a/(1-h)):
    assert 0 <= x < k <= y <= 1
    assert x*y - y*(x-h) == y*h
    assert (1-x)*(1-y) - y*(x-h) == a-y*(1-h) >= 0
    assert q2/(a*a+q2) == h
    if y == k:
        assert z*z-(x+y)*z+y*h < 0
    else:
        assert z*z-(x+y)*z+y*h == 0 and x+y-z == 1
print("PASS Schur endpoint controls at equal input data")
# Controls against common errors in the Schur and response calculations.
assert q2 != h and q2 / (a+q2) != h
assert (F(11, 24) < (F(16, 25) + F(14, 10)/32)**2)
assert F(14, 10)**2 < 2
eps = F(1, 4096)
assert 12*(eps+32*(2*eps))*(2*eps) <= eps
assert F(1, 16)**2*(1-(eps/16)**2) >= F(1, 32)**2
print("PASS lost pairing, wrong denominator and compressed response controls")
