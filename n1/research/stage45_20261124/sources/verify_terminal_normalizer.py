#!/usr/bin/env python3
"""Exact finite checks for the terminal reference theorem, not a uniform proof."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sympy as sp

ONE = (Q(1), Q(0), Q(0), Q(0))


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inverse(x):
    return (x[0], -x[1], -x[2], -x[3])


def chord_square(x):
    return 2-2*x[0]


def quaternion(values):
    square = sum(v*v for v in values)
    return ((1-square)/(1+square),) + tuple(2*v/(1+square) for v in values)


def commutator(x, y):
    return multiply(multiply(multiply(x, y), inverse(x)), inverse(y))


def neighbor(x, mu, periods):
    y = list(x)
    y[mu] = (y[mu]+1) % periods[mu]
    return tuple(y)


def lattice_check(periods, seed):
    sites = list(product(*(range(n) for n in periods)))
    volume = len(sites)
    links = {}
    counter = seed
    for x in sites:
        for mu in range(4):
            values = tuple(Q((counter*(k+2)+k*k) % 7-3, 4) for k in range(3))
            links[x, mu] = quaternion(values)
            counter += 1
    paths = {}
    tree = set()
    root = (0, 0, 0, 0)
    for x in sites:
        here = root
        transport = ONE
        for mu in range(4):
            for _ in range(x[mu]):
                tree.add((here, mu))
                transport = multiply(transport, links[here, mu])
                here = neighbor(here, mu, periods)
        assert here == x
        paths[x] = transport
    assert len(tree) == volume-1
    fixed = {
        (x, mu): multiply(multiply(paths[x], links[x, mu]),
                          inverse(paths[neighbor(x, mu, periods)]))
        for x in sites for mu in range(4)
    }
    assert all(fixed[edge] == ONE for edge in tree)
    closing = []
    holonomies = []
    for mu in range(4):
        x = [0, 0, 0, 0]
        x[mu] = periods[mu]-1
        edge = (tuple(x), mu)
        closing.append(edge)
        holonomies.append(fixed[edge])
    assert len(set(closing)) == 4
    residual = {}
    for x in sites:
        for mu in range(4):
            model = holonomies[mu] if x[mu] == periods[mu]-1 else ONE
            residual[x, mu] = multiply(fixed[x, mu], inverse(model))
    assert all(residual[edge] == ONE for edge in tree | set(closing))
    independent = set(fixed) - tree - set(closing)
    assert len(independent) == 3*volume-3
    energy = sum(chord_square(residual[e]) for e in independent)
    energy += sum(chord_square(commutator(holonomies[mu], holonomies[nu]))
                  for mu in range(4) for nu in range(mu+1, 4))
    plaquettes = Q(0)
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1, 4):
                loop = multiply(multiply(multiply(
                    fixed[x, mu], fixed[neighbor(x, mu, periods), nu]),
                    inverse(fixed[neighbor(x, nu, periods), mu])),
                    inverse(fixed[x, nu]))
                original_loop = multiply(multiply(multiply(
                    links[x, mu], links[neighbor(x, mu, periods), nu]),
                    inverse(links[neighbor(x, nu, periods), mu])),
                    inverse(links[x, nu]))
                assert chord_square(loop) == chord_square(original_loop)
                plaquettes += chord_square(loop)
    size = max(periods)
    lower_comparison = (27*volume+6)*size**4
    assert energy <= lower_comparison*plaquettes
    assert plaquettes <= 30*volume*energy
    return {
        "periods": periods, "seed": seed, "sites": volume,
        "independent_Haar_factors": 3*volume+1,
        "residual_Haar_factors": len(independent),
        "Haar_contraction_dimension": 9*volume+3,
        "comparison_energy": str(energy), "Wilson_action": str(2*plaquettes),
        "both_energy_comparisons": True,
    }


def algebra_checks():
    samples = [
        quaternion(tuple(Q(n, 5) for n in values))
        for values in product((-2, 0, 1), repeat=3)
    ]
    checked = 0
    for x in samples:
        assert multiply(x, inverse(x)) == ONE
        for y in samples:
            cross = (x[2]*y[3]-x[3]*y[2], x[3]*y[1]-x[1]*y[3],
                     x[1]*y[2]-x[2]*y[1])
            assert chord_square(commutator(x, y)) == 4*sum(v*v for v in cross)
            checked += 1

    # Half-angle Haar contraction: J=1/[4(1+a)] >=1/8.
    # For a=2r^2-1 and rational r, all entries below stay rational.
    half_angle_checks = []
    for r in (Q(1, 5), Q(1, 3), Q(1, 2), Q(2, 3), Q(4, 5), Q(1)):
        scalar = 2*r*r-1
        jacobian = 1/(4*(1+scalar))
        assert jacobian >= Q(1, 8)
        if scalar != 1:
            ratio = (1-r)/(1-scalar)
            assert ratio == 1/(2*(1+r))
            assert ratio <= Q(1, 2)
        half_angle_checks.append({"cos_half_angle": str(r), "Jacobian": str(jacobian)})

    pauli = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    ]
    two = sp.eye(2)
    zero = sp.zeros(2)
    gamma = [sp.BlockMatrix([[zero, two], [two, zero]]).as_explicit()]
    gamma += [sp.BlockMatrix([[zero, -sp.I*sigma], [sp.I*sigma, zero]]).as_explicit()
              for sigma in pauli]
    four = sp.eye(4)
    for i in range(4):
        for j in range(4):
            assert gamma[i]*gamma[j]+gamma[j]*gamma[i] == (
                2*four if i == j else sp.zeros(4))
    mass, scalar, *vector = sp.symbols("mass scalar v0 v1 v2 v3", real=True)
    matrix = (mass+scalar)*four
    for i in range(4):
        matrix += sp.I*vector[i]*gamma[i]
    expected = ((mass+scalar)**2 + sum(v*v for v in vector))**2
    assert sp.expand(matrix.det()-expected) == 0

    # The complete g_* substitution uses only positive quantities.
    a, pf, t, s, hp = sp.symbols("a pf t s hp", positive=True)
    dimension = sp.Symbol("d", integer=True, positive=True)
    gstar = sp.sqrt(2*sp.E*a)*(pf*(t*s)**dimension/(2*hp))**2
    error = hp*s**(-dimension)*(gstar**2/(2*sp.E*a))**sp.Rational(1, 4)
    assert sp.simplify(error-pf*t**dimension/2) == 0

    # Actual complete contact recursion and the scalar normalization test.
    for b in (1, 3, 9, 27, 81, 243):
        contact = Q(b-1, 2*b)
        assert Q(3*b-1, 6*b) == Q(1, 3)+contact/3
        assert 0 <= contact <= Q(1, 2)
    return {
        "exact_quaternion_commutator_checks": checked,
        "half_angle_Haar_checks": half_angle_checks,
        "complete_spinor_determinant_identity": True,
        "g_star_substitution": True,
        "all_contact_recursions": True,
    }


if __name__ == "__main__":
    certificate = {
        "author": "ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic",
        "human_operator": "Li Botao",
        "scope": "Finite exact checks only; the uniform theorem is the analytic proof.",
        "algebra": algebra_checks(),
        "lattices": [
            lattice_check((1, 1, 1, 1), 1),
            lattice_check((1, 2, 2, 2), 2),
            lattice_check((2, 2, 2, 2), 3),
        ],
    }
    path = Path(__file__).with_name("terminal_normalizer_certificate.json")
    path.write_text(json.dumps(certificate, indent=2)+"\n")
    print(json.dumps(certificate, indent=2))
