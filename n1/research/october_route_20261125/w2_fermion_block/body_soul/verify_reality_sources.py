#!/usr/bin/env python3
"""Exact auxiliary Majorana reality/source checks over Q(i,sqrt(3)).

This verifies finite algebra, not a physical lattice gap or an RG induction.
It retains every coefficient in each declared finite Grassmann algebra.
"""

import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import hashlib
import json
import random


class E:
    """a + b*i + c*sqrt(3) + d*i*sqrt(3), all four coefficients rational."""
    __slots__ = ("v",)

    def __init__(self, a=0, b=0, c=0, d=0):
        if isinstance(a, E):
            self.v = a.v
        else:
            self.v = tuple(F(x) for x in (a, b, c, d))

    def __bool__(self):
        return any(self.v)

    def __eq__(self, other):
        return self.v == E(other).v

    def __neg__(self):
        return E(*(-x for x in self.v))

    def __add__(self, other):
        other = E(other)
        return E(*(a+b for a, b in zip(self.v, other.v)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + -E(other)

    def __rsub__(self, other):
        return E(other) + -self

    def __mul__(self, other):
        other = E(other)
        out = [F(0)]*4
        for i, a in enumerate(self.v):
            if not a:
                continue
            for j, b in enumerate(other.v):
                if b:
                    out[i ^ j] += a*b*(-1 if i & j & 1 else 1)*(3 if i & j & 2 else 1)
        return E(*out)

    __rmul__ = __mul__

    def inverse(self):
        assert self
        a, b, c, d = self.v
        reflected = E(a, b, -c, -d)
        u, v, z, w = (self*reflected).v
        assert z == w == 0
        denominator = u*u+v*v
        return reflected*E(u/denominator, -v/denominator)

    def __truediv__(self, other):
        return self*E(other).inverse()

    def conj(self):
        a, b, c, d = self.v
        return E(a, -b, c, -d)

    def rational_real(self):
        a, b, c, d = self.v
        assert b == c == d == 0, self.v
        return a

    def encode(self):
        return [str(x) for x in self.v]


ZERO, ONE, I, SQRT3 = E(), E(1), E(0, 1), E(0, 0, 1)


def ident(n):
    return [[E(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def adjoint(a):
    return [[x.conj() for x in row] for row in transpose(a)]


def madd(a, b):
    return [[x+y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(c, a):
    return [[E(c)*x for x in row] for row in a]


def matmul(a, b):
    return [[sum((x*y for x, y in zip(row, col)), ZERO)
             for col in transpose(b)] for row in a]


def inverse(a):
    n = len(a)
    aug = [list(row)+erow for row, erow in zip(a, ident(n))]
    for j in range(n):
        pivot = next(k for k in range(j, n) if aug[k][j])
        aug[j], aug[pivot] = aug[pivot], aug[j]
        v = aug[j][j]
        aug[j] = [x/v for x in aug[j]]
        for k in range(n):
            if k != j and aug[k][j]:
                v = aug[k][j]
                aug[k] = [x-v*y for x, y in zip(aug[k], aug[j])]
    return [row[n:] for row in aug]


def kron(a, b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]


def pfaffian(a):
    n = len(a)
    if n == 0:
        return ONE
    out = ZERO
    for j in range(1, n):
        keep = [k for k in range(n) if k not in (0, j)]
        out += (-1)**(j+1)*a[0][j]*pfaffian([[a[k][l] for l in keep] for k in keep])
    return out


def clean(p):
    return {k: v for k, v in p.items() if v}


def padd(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, ZERO)+v
    return clean(out)


def pscale(c, p):
    return clean({k: E(c)*v for k, v in p.items()})


def pmul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            if a & b:
                continue
            crossings = sum((b & ((1 << i)-1)).bit_count()
                            for i in range(a.bit_length()) if a & (1 << i))
            key = a | b
            value = (-1 if crossings % 2 else 1)*x*y
            out[key] = out.get(key, ZERO)+value
    return clean(out)


def pexp(p, n):
    assert not p.get(0, ZERO)
    out, term = {0: ONE}, {0: ONE}
    for k in range(1, n+1):
        term = pscale(F(1, k), pmul(term, p))
        if not term:
            break
        out = padd(out, term)
    return out


def var(i):
    return {1 << i: ONE}


def linear(a, vector):
    return [sum_poly([pscale(c, v) for c, v in zip(row, vector)]) for row in a]


def sum_poly(parts):
    out = {}
    for p in parts:
        out = padd(out, p)
    return out


def quadratic(left, a, right):
    return sum_poly([pscale(a[i][j], pmul(left[i], right[j]))
                     for i in range(len(left)) for j in range(len(right)) if a[i][j]])


def integrate_first_four(p, c):
    top = 15
    return pscale(ONE/pfaffian(c), {mask ^ top: value for mask, value in p.items()
                                  if mask & top == top})


def expectation(p, covariance):
    out = ZERO
    for mask, value in p.items():
        indices = [i for i in range(len(covariance)) if mask & (1 << i)]
        if len(indices) % 2 == 0:
            out += value*pfaffian([[covariance[i][j] for j in indices] for i in indices])
    return out


def expectation_first_four(p, covariance):
    out = {}
    for mask, value in p.items():
        fine = mask & 15
        indices = [i for i in range(4) if fine & (1 << i)]
        if len(indices) % 2 == 0:
            moment = pfaffian([[covariance[i][j] for j in indices] for i in indices])
            external = mask ^ fine
            out[external] = out.get(external, ZERO)+value*moment
    return clean(out)


def J(p):
    out = {}
    for mask, value in p.items():
        term = {0: value.conj()}
        for i in range(mask.bit_length()):
            if mask & (1 << i):
                # B=-I_2 tensor epsilon: (theta0,theta1)->(-theta1,theta0).
                term = pmul(term, pscale(-1 if i % 2 == 0 else 1, var(i ^ 1)))
        out = padd(out, term)
    return out


def spin_matrices():
    s1 = [[ZERO, ONE], [ONE, ZERO]]
    s2 = [[ZERO, -I], [I, ZERO]]
    s3 = [[ONE, ZERO], [ZERO, -ONE]]
    eps = [[ZERO, ONE], [-ONE, ZERO]]
    gammas = [kron(s3, ident(2))]+[scale(-1, kron(s2, s)) for s in (s1, s2, s3)]
    c = kron(s1, eps)
    b = scale(-1, kron(ident(2), eps))
    g5 = matmul(matmul(matmul(gammas[0], gammas[1]), gammas[2]), gammas[3])
    return c, b, gammas, g5


def check_source_identity(c, b, gammas, g5):
    psi = [var(i) for i in range(4)]
    chi = [var(i+4) for i in range(4)]
    eta = [var(i+8) for i in range(4)]
    cubic = matmul(matmul(gammas[0], gammas[1]), gammas[2])
    cases = [(F(2), F(1, 3), F(1, 5), F(1, 2)),
             (F(1), F(0), F(1, 3), F(2, 3)),
             (F(0), F(0), F(0), F(1))]
    results = []
    for mass, z, t, q in cases:
        d = madd(madd(scale(mass, ident(4)), scale(z, g5)), scale(t, cubic))
        m = madd(d, scale(q*q, ident(4)))
        mi, ci = inverse(m), inverse(c)
        assert matmul(transpose(m), c) == matmul(c, m)
        assert [[x.conj() for x in row] for row in m] == matmul(matmul(b, m), inverse(b))
        ratio = (pfaffian(matmul(c, m))/pfaffian(c)).rational_real()
        assert ratio > 0
        for physical in (False, True):
            coefficient = 3 if physical else 1
            shift = E(q)/SQRT3 if physical else E(q)
            center = [padd(x, pscale(-shift, y)) for x, y in zip(chi, psi)]
            kernel = pscale(F(1, coefficient**2), pexp(
                pscale(F(-coefficient, 2), quadratic(center, c, center)), 12))
            bare = pexp(padd(pscale(F(-1, 2), quadratic(psi, matmul(c, d), psi)),
                             quadratic(eta, ident(4), psi)), 12)
            lhs = integrate_first_four(pmul(kernel, bare), c)
            dp = scale(coefficient, madd(ident(4), scale(-q*q, mi)))
            cross = scale(SQRT3*q if physical else E(q), mi)
            source_contact = matmul(mi, ci)
            exponent = sum_poly([
                pscale(F(-1, 2), quadratic(chi, matmul(c, dp), chi)),
                quadratic(eta, cross, chi),
                pscale(F(-1, 2), quadratic(eta, source_contact, eta))])
            rhs = pscale(F(1, coefficient**2)*ratio, pexp(exponent, 12))
            assert lhs == rhs
            assert J(lhs) == lhs
            # Independent interaction control: integrate the original quartic
            # directly, then compare with its complete translated polynomial.
            quartic = {15: E(F(1, 5))}
            lhs_interacting = integrate_first_four(
                pmul(pmul(kernel, bare), padd({0: ONE}, pscale(-1, quartic))), c)
            mixed_shift = linear(cross, chi)
            source_shift = linear(scale(-1, source_contact), eta)
            translated = {0: ONE}
            for i in range(4):
                translated = pmul(translated,
                                  sum_poly([psi[i], mixed_shift[i], source_shift[i]]))
            interacting_factor = expectation_first_four(
                padd({0: ONE}, pscale(F(-1, 5), translated)), inverse(matmul(c, m)))
            rhs_interacting = pmul(rhs, interacting_factor)
            assert lhs_interacting == rhs_interacting
            assert J(lhs_interacting) == lhs_interacting
            # Integrating retained chi preserves the COMPLETE original eta polynomial.
            coarse_top = 15 << 4
            integrated = pscale(ONE/pfaffian(c), {
                mask ^ coarse_top: value for mask, value in lhs.items()
                if mask & coarse_top == coarse_top})
            original = integrate_first_four(bare, c)
            assert integrated == original
            if mass == z == t == 0:
                assert original.get(0, ZERO) == ZERO
                assert original.get(15 << 8, ZERO) != ZERO
            results.append({"mass": str(mass), "gamma5_coefficient": str(z),
                            "antihermitian_coefficient": str(t), "Q": str(q),
                            "kernel": "canonical physical" if physical else "N15 unrescaled",
                            "pfaffian_ratio": str(ratio), "all_output_coefficients": len(lhs),
                            "full_original_source_coefficients": len(original),
                            "exact_identity": True, "exact_reality": True,
                            "exact_quartic_source_identity": True,
                            "all_interacting_output_coefficients": len(lhs_interacting),
                            "zero_vacuum_case": mass == z == t == 0})
    return results


def check_gram_and_quartics(c, b, gammas, g5):
    cf, bf = kron(ident(2), c), kron(ident(2), b)
    s = [[ZERO, ONE], [-ONE, ZERO]]
    m = madd(madd(scale(2, ident(8)), scale(F(1, 2), kron(ident(2), g5))),
             scale(F(1, 3), kron(s, gammas[0])))
    gamma = F(3, 2)
    assert matmul(transpose(m), cf) == matmul(cf, m)
    assert [[x.conj() for x in row] for row in m] == matmul(matmul(bf, m), inverse(bf))
    assert scale(F(1, 2), madd(m, adjoint(m))) == madd(scale(2, ident(8)), scale(F(1, 2), kron(ident(2), g5)))
    covariance = inverse(matmul(cf, m))
    tested = 0
    for mask in range(256):
        indices = [i for i in range(8) if mask & (1 << i)]
        moment = expectation({mask: ONE}, covariance)
        if len(indices) % 2:
            assert moment == ZERO
        else:
            absolute_squared = (moment*moment.conj()).rational_real()
            assert absolute_squared <= gamma**(-len(indices))
        tested += 1
    rng = random.Random(20261125)
    fourth = [sum(1 << i for i in indices) for indices in combinations(range(8), 4)]
    quartics = []
    for _ in range(12):
        raw = {mask: E(F(rng.randint(-2, 2), 4096), F(rng.randint(-2, 2), 4096))
               for mask in fourth}
        w = pscale(F(1, 2), padd(raw, J(raw)))
        assert J(w) == w
        norm_upper = sum(abs(v.v[0])+abs(v.v[1]) for v in w.values())
        assert norm_upper <= F(1, 4)
        value = expectation(pexp(pscale(-1, w), 8), covariance).rational_real()
        assert value >= F(2, 3)
        quartics.append({"coefficient_norm_upper_at_h1": str(norm_upper),
                         "exact_expectation": str(value), "real_and_positive": True})
    return {"fine_coordinates": 8, "gap": str(gamma), "all_monomials_checked": tested,
            "moment_bound": "|<psi_I>| <= gamma^(-|I|/2)",
            "random_J_invariant_quartic_cases": quartics}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    c, b, gammas, g5 = spin_matrices()
    assert matmul(b, b) == scale(-1, ident(4))
    assert matmul(matmul(transpose(b), c), b) == c
    assert pfaffian(c) == -ONE
    for mask in range(1 << 12):
        monomial = {mask: E(F(1, 7), F(2, 9), F(3, 11), F(4, 13))}
        assert J(J(monomial)) == pscale((-1)**mask.bit_count(), monomial)
    # A real quaternionic Majorana matrix can have a negative oriented Pfaffian
    # when its accretive gap is absent.
    bad = madd(ident(4), scale(2, g5))
    bad_ratio = (pfaffian(matmul(c, bad))/pfaffian(c)).rational_real()
    assert bad_ratio == -3
    local = F(1, 16)
    first_failure = next(v for v in range(1, 40) if (1+local)**v >= 2)
    assert first_failure == 12
    result = {
        "schema": 1, "status": "PASS", "arithmetic": "Q(i,sqrt(3)), exact fractions",
        "scope": "Auxiliary spin/Grassmann algebra and source identity, not a physical lattice/RG estimate",
        "source_pin": "17afe8b9a789252b287ff4faab11af546ad16052",
        "canonical_pin": "82be13a88f2fc0b8f30fa39f2201da0fc538b63f",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "quaternionic_reality": {"B_squared": "-I", "J_squared": "(-1)^degree",
                                  "basis_monomials_checked": 4096,
                                  "involution_on_even_algebra": True,
                                  "involution_on_full_algebra": False},
        "source_identity": check_source_identity(c, b, gammas, g5),
        "gram_and_interactions": check_gram_and_quartics(c, b, gammas, g5),
        "without_gap": {"matrix": "I+2 gamma5", "oriented_pfaffian": str(bad_ratio)},
        "local_global_smallness": {"one_block_quartic": str(local),
                                   "expectation_at_volume_v": "(17/16)^v",
                                   "first_volume_violating_S": first_failure,
                                   "numerator_at_v12": str(17**12),
                                   "twice_denominator_at_v12": str(2*16**12),
                                   "positive_at_every_volume": True},
        "excluded_claims": ["actual critical-mass interval", "uniform interacting local norm",
                            "closed repeated physical step", "new score", "Lean verification"]}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": result["status"], "source_cases": len(result["source_identity"]),
                      "J_basis_cases": 4096, "moment_cases": 256, "quartic_cases": 12,
                      "first_local_global_failure_volume": first_failure}, sort_keys=True))


if __name__ == "__main__":
    main()
