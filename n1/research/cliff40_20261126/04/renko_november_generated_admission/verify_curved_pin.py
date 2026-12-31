"""Exact finite checks only; the Haar and volume theorem is a written proof.

Run: python -I -B outputs/verify_curved_pin.py
Standard library; Fraction arithmetic, no sampling and no floats.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

checks = 0


def check(condition):
    global checks
    assert condition
    checks += 1


ONE = (F(1), F(0), F(0), F(0))


def mul(a, b):
    w, x, y, z = a
    s, u, v, t = b
    return (w*s-x*u-y*v-z*t, w*u+x*s+y*t-z*v,
            w*v-x*t+y*s+z*u, w*t+x*v-y*u+z*s)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def chord2(a, b=ONE):
    return sum((x-y)**2 for x, y in zip(a, b))


def rotation(axis, denominator):
    t = F(1, denominator)
    out = [(1-t*t)/(1+t*t), F(0), F(0), F(0)]
    out[axis+1] = 2*t/(1+t*t)
    return tuple(out)


def step(x, mu, amount=1):
    return tuple(a + (amount if i == mu else 0) for i, a in enumerate(x))


def inside(x, r):
    return all(0 <= a <= r for a in x)


def boundary(x, r):
    return inside(x, r) and any(a in (0, r) for a in x)


def fixture(r):
    def link(x, mu):
        y = step(x, mu)
        if not (inside(x, r) and inside(y, r)):
            return ONE
        # A boundary edge has a constant boundary coordinate other than mu.
        if any(x[j] in (0, r) for j in range(4) if j != mu):
            return ONE
        return rotation((sum(x)+mu) % 3, 500+sum((j+1)*a for j, a in enumerate(x))+mu)

    def transport(x, order):
        at, q = (0, 0, 0, 0), ONE
        for mu in order:
            for _ in range(x[mu]):
                q = mul(q, link(at, mu))
                at = step(at, mu)
        check(at == x)
        return q

    sites = list(product(range(r+1), repeat=4))
    gauge = {x: transport(x, range(4)) for x in sites}
    w2 = F(0)
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1, 4):
                if x[mu] == r or x[nu] == r:
                    continue
                plaquette = mul(mul(mul(link(x, mu), link(step(x, mu), nu)),
                                    inv(link(step(x, nu), mu))), inv(link(x, nu)))
                w2 = max(w2, chord2(plaquette))
    check(w2 > 0)

    # Explicitly compare each boundary transport with an identity boundary path.
    for x in sites:
        if not boundary(x, r):
            continue
        zeros = [j for j in range(4) if x[j] == 0]
        if zeros:
            order = [j for j in range(4) if j != zeros[0]] + [zeros[0]]
        else:
            j = next(j for j in range(4) if x[j] == r)
            order = [j] + [i for i in range(4) if i != j]
        check(transport(x, order) == ONE)
        area = sum(x[order[i]]*x[order[j]] for i in range(4)
                   for j in range(i+1, 4) if order[i] > order[j])
        check(area <= 6*r*r)
        check(chord2(gauge[x]) <= area*area*w2)

    affected = set()
    changed = 0
    for x in sites:
        for mu in range(4):
            affected.add((x, mu))
            affected.add((step(x, mu, -1), mu))
    check(len(affected) == 4*(r+1)**4+4*(r+1)**3)
    check(len(affected) <= 8*(r+1)**4)
    for x, mu in affected:
        y = step(x, mu)
        new = mul(mul(gauge.get(x, ONE), link(x, mu)), inv(gauge.get(y, ONE)))
        if new != ONE:
            changed += 1
        check(chord2(new) <= (6*r*r)**2*w2)
        if inside(x, r) and inside(y, r):
            area = sum(x[j] for j in range(mu+1, 4))
            check(chord2(new) <= area*area*w2)
    check(changed > 0)
    print(f"noncommuting curvature/gauge fixture r={r}: {len(affected)} incident bonds; exact PASS")


def constants_and_negative_controls():
    delta0, x0, eps = F(1, 648), F(1, 22674816), F(1, 576)
    check(64*eps*eps == F(1, 5184))
    check(3*x0 < F(1, 5184))
    check(delta0/2 - 3*x0 - 64*eps*eps >= F(1, 2592))
    # Mistaking fundamental chord for adjoint defect loses a factor of two.
    wrong_eps = F(1, 288)
    check(delta0/2 - 3*x0 - 64*wrong_eps*wrong_eps < 0)
    for s in (F(1, 4), F(1, 2), F(3, 4)):
        for a, b in product(range(-5, 6), repeat=2):
            residual = (a+b)**2 - s*a*a + s*b*b/(1-s)
            check(residual == ((1-s)*a+b)**2/(1-s))
            check(residual >= 0)
    # Pointwise energy floor under the original allowed signed mass interval.
    for x in (F(0), x0, F(1, 2592)):
        check(1-54*x > 0)
        for v2, y in product(range(5), repeat=2):
            u2 = 2*v2+54*y
            check(3*(y-x*u2)+6*x*v2 == 3*(1-54*x)*y)
    # Exact finite evidence for e^(1/2)<2; the all-orders argument is in the note.
    for n in range(1, 31):
        check(sum(F(1, 2**k*factorial(k)) for k in range(n+1)) < 2)
    for r in range(1, 20):
        for t in (F(1), F(10), F(1000)):
            w = min(F(1, 3456*r*r), F(1, 192*r*r*(r+1)**4)/t)
            check(6*r*r*w <= eps)
            check(t*48*r*r*(r+1)**4*w <= F(1, 4))
    # Gauge/curvature alone cannot imply the finite total-tilt budget.
    one = F(1, 1000)
    check(10000*one > F(1, 4))
    # Correct original kernel: (3/2)*(1/sqrt(3))^2 = 1/2.
    check(F(3, 2)*F(1, 3) == F(1, 2))
    check(F(1, 9)**2 * 81 == 1)


if __name__ == "__main__":
    constants_and_negative_controls()
    fixture(2)
    fixture(3)
    print(f"PASS: {checks} exact checks. No Haar integration or Lean verification is claimed.")
