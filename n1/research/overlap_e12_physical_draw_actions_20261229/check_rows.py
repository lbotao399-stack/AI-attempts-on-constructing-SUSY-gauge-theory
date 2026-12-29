"""Two primary directions, finite recovery, and the six ordered breaking terms."""
from fractions import Fraction as F
from itertools import product


def recover(p, e, w, nu, b, a, k):
    raw = p - e - w
    return raw + (nu - p) + (b - nu) - (a - e - w) + k


def check(q, z, a, b, h, j):
    beta = a + b / q
    lam = b / (z * q)
    # alpha minus lambda times (qZ E2 - Z E1)
    if (a + lam*z, b - lam*q*z) != (beta, 0):
        raise ValueError("primary")
    if not beta:
        return 0
    al = z / beta * (a - lam * b)
    ag = -(j + al) / q
    kg = h / q
    kl = -q * kg
    if -al - kl - q * (ag + kg) != j:
        raise ValueError("positive derivative")
    first = [F(i - 3, i + 2) * b for i in range(5)]
    e = [*first, q - 1 - sum(first)]
    breaking = [F(i * i - 3, 2 * i + 1) for i in range(6)]
    new = [u - v * kg for u, v in zip(breaking, e)]
    if sum(new) - (al + kl + ag + kg) != sum(breaking) - al - ag:
        raise ValueError("breaking")
    eps = F(1, 101)
    for row, k, graph in ((al, kl, 0), (ag, kg, 3 * a)):
        obs = k + eps
        draw = recover(a, b, graph, h - 2*b, row, obs, k)
        if draw + obs != row + k or draw != row - eps:
            raise ValueError("recovery")
        # The same unit with and without the elementary incident addition.
        if recover(b + graph, b, graph, a, 0, k, k):
            raise ValueError("unit")
        if k and not recover(b + graph, b, graph, a, 0, k, 0):
            raise ValueError("unit obstruction")
    return 1


def main():
    qs = [F(k, 4) for k in (1, 3, 4, 5, 7)]
    zs = [F(-3), F(1, 2), F(5)]
    values = [F(k, 3) for k in range(-2, 3)]
    passed = sum(check(*t) for t in product(qs, zs, values, values, values, values))
    total = len(qs) * len(zs) * len(values)**4
    if passed == total or passed < 8000:
        raise ValueError((total, passed))
    print(f"PASS {passed} rational row systems, {total-passed} singular calibrations excluded")


if __name__ == "__main__":
    main()
