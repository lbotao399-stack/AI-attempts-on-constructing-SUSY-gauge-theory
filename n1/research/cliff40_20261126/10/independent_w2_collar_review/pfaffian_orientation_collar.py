"""Exact three-atom tests for a sufficient relative normalization criterion."""
from fractions import Fraction as Q


def verify(weights, amplitudes, slopes, bad, radius):
    mass = sum(w * abs(p) for w, p in zip(weights, amplitudes))
    full0 = sum(w * p for w, p in zip(weights, amplitudes))
    sigma = abs(full0) / mass
    eta = radius * sum(w * abs(d) for w, d in zip(weights, slopes)) / mass
    theta = sum(w * (abs(p) + radius * abs(d))
                for w, p, d, b in zip(weights, amplitudes, slopes, bad) if b) / mass
    return mass, full0, sigma, eta, theta


m, full0, s, e, t = verify(
    [Q(4, 5), Q(1, 10), Q(1, 10)], [1, -1, 1], [1, 0, -1],
    [False, False, True], Q(1, 20))
assert (m, full0, s, e, t) == (1, Q(4, 5), Q(4, 5), Q(9, 200), Q(21, 200))
assert s - e - t == Q(13, 20)
assert t / (s - e) == Q(21, 151)
print(f"strict fixture: average sign={s}, complex perturbation={e}, bad absolute mass={t}")
print(f"strict fixture: trimmed floor={(s-e-t)*m}, relative loss bound={t/(s-e)}")

p = Q(1, 10_000)
m, full0, s, e, t = verify(
    [(1 + p*p)/2, (1 - 2*p - p*p)/2, p], [1, -1, -1], [0, 0, 1],
    [False, False, True], p)
assert full0 == p*p and s == p*p and e == p*p and t == p*(1+p)
assert full0 - p*p == 0
print(f"failure: average sign={s}, perturbation={e}, bad absolute mass={t}, D(-p)=0")
