"""Exact held SU(2) density scores for one crossing plaquette.

Take H = -i sigma_1, K = -i sigma_2 and HK = -i sigma_3. Two positive
parallel crossings u0 = 1, u1 = exp(omega t K) with identity side edges
give the face u0 u1^-1 in a local lift. Its chord 2 sin(t) exceeds t for
small positive t. The no-flag test at an incident vertex fails and stays
fixed when only the copied link moves to exp(s t H). This is a separated
term. We take t' = t and a centered real two-link precision P tensor I_3
as a fixture. P is not identified with the actual interacting marginal.

Put v = 1/S, g = t v, s = v z. Compute K(v z)/K(0) for the density K
relative to held Haar measure. All z derivatives at zero through six are
tested through t^6, retaining v exactly. The quadratic numerator needs
two more t powers before division by g^2.
"""

import json
from math import comb, factorial, prod

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring


R, t, z, v = ring("t z v", QQ)
one = R.one
omega = 2
p, q, r = QQ(2), QQ(-1, 2), QQ(3, 2)
assert p > 0 and p * r > q * q
total = p + 2 * q + r


def cut(f, order=8):
    return R.from_dict({e: c for e, c in f.items() if e[0] <= order and e[1] <= 6})


def axis_exp(angle, axis):
    a = [R.zero] * 4
    for j in range(9):
        a[axis if j % 2 else 0] += (-1) ** (j // 2) * angle**j / factorial(j)
    return tuple(map(cut, a))


def multiply(a, b):
    w, x, y, h = a
    W, X, Y, B = b
    return tuple(map(cut, (w*W - x*X - y*Y - h*B, w*X + x*W + y*B - h*Y,
                           w*Y - x*B + y*W + h*X, w*B + x*Y - y*X + h*W)))


def dot(a, b):
    return cut(sum(x * y for x, y in zip(a, b, strict=True)))


def log_and_inverse_jacobian(a):
    assert dot(a, a) == one
    squared = dot(a[1:], a[1:])
    # For w near +1 the log multiplier is asin(|Im a|)/|Im a|.
    f = R.zero
    for j in reversed(range(5)):
        f = cut(f * squared + QQ(comb(2*j, j), 4**j * (2*j + 1)))
    return tuple(cut(f * x) for x in a[1:]), cut(f * f)


def held_scores():
    moving_inverse = axis_exp(-t * v * z, 1)
    relative = multiply(axis_exp(omega * t, 2), moving_inverse)
    a, ja = log_and_inverse_jacobian(moving_inverse)
    b, jb = log_and_inverse_jacobian(relative)
    assert a == (-t*v*z, R.zero, R.zero)
    assert tuple(x.subs(z, 0) for x in b) == (R.zero, omega*t, R.zero)
    assert b[2].get((2, 1, 1)) == omega
    energy = p * dot(a, a) + 2 * q * dot(a, b) + r * dot(b, b)
    difference = energy - energy.subs(z, 0)
    # Orthogonality cancels the potentially divergent linear term.
    assert all(i >= 2 and j == k and j >= 2 and j % 2 == 0 for i, j, k in difference)
    exponent = R.from_dict({(i-2, j, k-2): -c/2 for (i, j, k), c in difference.items()})
    assert exponent.subs(t, 0) == -total * z**2 / 2
    gaussian = one
    for j in (3, 2, 1):
        gaussian = cut(one + exponent * gaussian / j, 6)
    # Divide by the zero-displacement value of the inverse Haar factors.
    haar = cut(ja * jb, 6)
    offset = haar.subs(z, 0) - one
    haar = cut(haar * (one - offset + offset**2 - offset**3), 6)
    density = cut(haar * gaussian, 6)
    assert density.subs(z, 0) == one
    assert all(i % 2 == j % 2 == k % 2 == 0 for i, j, k in density)
    return [factorial(j) * density.coeff_wrt(z, j) for j in (2, 4, 6)]


def finite_angle_check():
    # Independent finite-angle second derivative. Use x = s t and
    # theta(x) = arccos(cos(alpha) cos(x)), alpha = omega t = pi/4.
    x = sp.Symbol("x", real=True)
    alpha = sp.pi / 4
    theta = sp.acos(sp.cos(alpha) * sp.cos(x))
    cross = x * sp.sin(x) * sp.cos(alpha) * theta / sp.sin(theta)
    energy = sp.sympify(p) * x**2 + 2 * sp.sympify(q) * cross + sp.sympify(r) * theta**2
    # x^2/3 is the log inverse Haar factor of link zero through order two.
    log_haar = x**2 / 3 + 2 * sp.log(theta / sp.sin(theta))
    for f, second in ((energy, 2 * (p + (2*q + r) * alpha)),
                      (log_haar, 2 * (1/sp.Integer(3) + 1/alpha - 1))):
        assert sp.diff(f, x).subs(x, 0) == 0
        assert sp.simplify(sp.diff(f, x, 2).subs(x, 0) - second) == 0


def main():
    scores = held_scores()
    limits = []
    for k, score in enumerate(scores, 1):
        odd = prod(range(1, 2*k, 2))
        leading = odd * (-total)**k
        assert score.subs(t, 0) == leading * one
        # Nonzero curvature of the log and both inverse Haar factors.
        correction = (2*q + r) * omega**2 * one / 6 + 2*v**2 / 3
        assert score.coeff_wrt(t, 2) == 2*k * odd * (-total)**(k-1) * correction
        limits.append(str(leading))
    finite_angle_check()
    data = {
        "P": [[str(p), str(q)], [str(q), str(r)]],
        "even_scaled_limits": limits,
        "finite_angle_second_check": "pi/4",
        "odd_scores_zero": True,
        "omega": omega,
        "orders": [2, 4, 6],
        "scope": "held density fixture only",
        "series_orders_t_z": [6, 6],
        "v": "1/S",
    }
    print(json.dumps(data, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
