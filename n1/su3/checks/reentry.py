"""Regressions for compact coordinates, pinned skew squares and their signs."""
from itertools import product
import numpy as np
from finite import C, close, eye, pfaffian, su3

hard = 0
for x in product(range(3), repeat=4):
    for j in range(4):
        if x[j] == 2:
            if sum(x) == 2:
                continue  # fixed root product
            swaps = 3 * sum(x[i] for i in range(4) if i != j)
        else:
            swaps = sum(x[j+1:])
            if swaps == 0:
                continue  # tree
        assert 0 < swaps <= 18
        hard += 1
assert hard == 240
M = 4096 * (1 + hard * (4 * 144)**2)
assert hard * 36**2 + 6 * 9**2 < M
assert hard * 18**2 + 6 * 73**2 < M

for u in [np.exp(2j * np.pi * k / 3) * eye(3) for k in (1, 2)] + [
        su3(a) for a in (.0001, .01, .2, 1)]:
    f = (u - u.conj().T) / 2
    f -= eye(3) * np.trace(f) / 3
    s = np.linalg.norm(u - eye(3))**2
    close(s - np.linalg.norm(f)**2, np.linalg.norm(u - eye(3) - f)**2)
    if s > 8:
        close(f, 0)
        close(s, 9)

c = C[:32, :32]
pairs = [[i, i+8] for i in list(range(8)) + list(range(16, 24))]
rng = np.random.default_rng(3339)
q, _ = np.linalg.qr(rng.normal(size=(8, 8)))
rot = np.kron(eye(4), q)
# Including a singular unpinned form. No inverse of it in the cancellation.
for m in (0, .2, 1):
    a = c @ rot @ np.diag(np.tile([m, .25, .5, 1, .1, .2, .3, .4], 4)) @ rot.T
    g = np.linalg.inv(a + c)
    w = c - c @ g @ c
    close(g + g @ c @ g, 2*g - g @ a @ g)
    close(eye(32) - a @ g, c @ g)
    for n in (0, 1, 2, 7, 12, 16):
        idx = sorted(i for k in rng.permutation(16)[:n] for i in pairs[k])
        bar = np.array([i for i in range(32) if i not in idx], dtype=int)
        sl = np.ix_(bar, bar)
        mass = np.zeros(32)
        mass[idx] = 1
        expected = pfaffian(a + c * mass)
        close(pfaffian(a+c) * pfaffian(w[sl]) / pfaffian(c[sl]), expected)
        assert expected.real >= -1e-12
    if m:
        inv = np.linalg.inv(a)
        close(g + g @ c @ g + (c @ g).T @ inv @ (c @ g), inv)
        close(g + g @ c @ np.linalg.inv(w) @ (g @ c).T, inv)

# Conditional square at width 3 given the two endpoints.
q = rng.normal(size=(2, 9))
q = np.linalg.qr(q.T)[0].T
p = q.T @ q
r = (eye(9) - p/4) / 3
close((3*eye(9) + p) @ r, eye(9))
close(r @ q.T, q.T / 4)
close(3 * eye(2) - 3*q @ r @ q.T, eye(2) / ((1-1/9)/2))
print("240 hard links, SU(3) projected face, 16 pair deletions and two-step signs OK")
