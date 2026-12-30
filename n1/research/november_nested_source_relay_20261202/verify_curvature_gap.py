#!/usr/bin/env python3
"""Independent exact checks for the native corner-block curvature estimate.

Author: OpenAI ChatGPT GPT-6 Astra Pro /root/acceptance_audit.
Human operator: Li Botao. Internal AI verification, not formal verification.
Native path source: PR293, 959d2f934e23b7d6f068c6b246a52325e4cc9261,
n1/research/november_nested_source_relay_20261202/verify_nested.js.
The checks do not sample the physical gauge measure or prove the theorem.
"""
from fractions import Fraction as F
from itertools import product
import json


def add(x, mu, step=1):
    y = list(x)
    y[mu] += step
    return tuple(y)


def native_word(x, b):
    # Construct the actual endpoint-to-root path, then reverse it.
    removal = []
    z = x
    scale = 1
    seen = set()
    while scale < b:
        for mu in range(4):
            steps = ((x[mu] // scale) % 3) * scale
            for _ in range(steps):
                edge = (z, mu)
                assert edge not in seen
                seen.add(edge)
                removal.append(mu)
                z = add(z, mu, -1)
                assert all(0 <= a < b for a in z)
        scale *= 3
    assert z == (0, 0, 0, 0)
    return tuple(reversed(removal))


def lexical_word(x):
    # Root-to-site order reverses the proof's site-to-root increasing removal.
    return tuple(mu for mu in reversed(range(4)) for _ in range(x[mu]))


def inversions(word):
    counts = [0] * 4
    inv = 0
    for mu in word:
        inv += sum(counts[:mu])
        counts[mu] += 1
    return inv


geometry = []
for b in (3, 9):
    path_count = edge_count = 0
    max_path_area = max_edge_area = 0
    for x in product(range(b), repeat=4):
        word = native_word(x, b)
        assert len(word) == sum(x) <= 4 * (b - 1)
        assert tuple(word.count(mu) for mu in range(4)) == x
        path_area = inversions(word)
        assert path_area <= sum(x[i] * x[j] for i in range(4) for j in range(i + 1, 4))
        assert path_area <= 6 * (b - 1) ** 2
        max_path_area = max(max_path_area, path_area)
        path_count += 1
        for mu in range(4):
            if x[mu] == b - 1:
                continue
            joined = lexical_word(x) + (mu,)
            area = inversions(joined)
            assert area == sum(x[:mu]) <= 3 * (b - 1)
            assert tuple(joined.count(nu) for nu in range(4)) == add(x, mu)
            max_edge_area = max(max_edge_area, area)
            edge_count += 1
    geometry.append({"b": b, "all_paths": path_count, "all_internal_edges": edge_count,
                     "max_path_swap_area": max_path_area, "max_edge_swap_area": max_edge_area})

# Exact constants in the triangle, square, and pin comparison steps.
constant_checks = []
for b in (3, 9, 27, 81):
    epsilon = F(1, 18 * b * b)
    assert 3 * b * (b - 1) + 6 * (b - 1) ** 2 <= 9 * b * b
    assert 1 - 9 * b * b * epsilon == F(1, 2)
    assert F(2, b - 1) >= F(8, 4 * b * b)
    assert F(1, 2) == F(2 * b * b, 4 * b * b)
    assert F(1, 4 * b * b) - F(1, 8 * b * b) == F(1, 8 * b * b)
    constant_checks.append({"b": b, "curvature_cap": str(epsilon),
                            "zero_mass_gap": str(F(1, 4 * b * b))})


def qmul(a, b):
    return (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
    )


def qinv(a):
    return (a[0], -a[1], -a[2], -a[3])


def adjoint(a, v):
    r = qmul(qmul(a, (F(0), *v)), qinv(a))
    assert r[0] == 0
    return r[1:]


def chord_sq(a):
    assert sum(t*t for t in a) == 1
    return 4 * sum(t*t for t in a[1:])


one = (F(1), F(0), F(0), F(0))
b = 3
sites = tuple(product(range(b), repeat=4))
links = {}
for x in sites:
    for mu in range(4):
        if x[mu] == b - 1:
            continue
        n = 1 + (sum(x) + 2*mu) % 3
        r = F(n if (sum(x) + mu) % 2 == 0 else -n, 100000)
        quat = [F(0)] * 4
        quat[0] = (1-r*r)/(1+r*r)
        quat[1+(sum(x)+mu) % 3] = 2*r/(1+r*r)
        links[(x, mu)] = tuple(quat)


def transport(word):
    result = one
    x = (0, 0, 0, 0)
    for mu in word:
        result = qmul(result, links[(x, mu)])
        x = add(x, mu)
    return result


lex = {x: transport(lexical_word(x)) for x in sites}
native = {x: transport(native_word(x, b)) for x in sites}
plaquettes = []
for x in sites:
    for mu in range(4):
        for nu in range(mu + 1, 4):
            if x[mu] == b-1 or x[nu] == b-1:
                continue
            p = qmul(qmul(qmul(links[(x, mu)], links[(add(x, mu), nu)]),
                           qinv(links[(add(x, nu), mu)])), qinv(links[(x, nu)]))
            plaquettes.append(chord_sq(p))
delta_sq = max(plaquettes)
assert delta_sq > 0
assert delta_sq <= F(1, 18*b*b)**2
for (x, mu), u in links.items():
    frame = qmul(qmul(lex[x], u), qinv(lex[add(x, mu)]))
    assert chord_sq(frame) <= (3*(b-1))**2 * delta_sq
for x in sites:
    difference = qmul(native[x], qinv(lex[x]))
    assert chord_sq(difference) <= (6*(b-1)**2)**2 * delta_sq

# Full three-colour vectors in the same original fine field, before projection.
fields = [
    {x: (F(1), F(0), F(0)) for x in sites},
    {x: (F(x[0]-1), F(x[1]-1), F(x[2]-x[3])) for x in sites},
    {x: (F(1+x[0]*x[3], 3), F((-1)**sum(x), 5), F(x[1]+2*x[2]-3, 7)) for x in sites},
]
for psi in fields:
    norm = sum(sum(z*z for z in psi[x]) for x in sites)
    energy = F(0)
    for (x, mu), u in links.items():
        moved = adjoint(u, psi[add(x, mu)])
        energy += sum((moved[k]-psi[x][k])**2 for k in range(3))
    qvalue = [F(0)]*3
    for x in sites:
        moved = adjoint(native[x], psi[x])
        for k in range(3):
            qvalue[k] += moved[k]/(b*b)
    qnorm = sum(z*z for z in qvalue)
    assert norm <= 2*b*b*energy + 8*qnorm
    assert F(1, 2)*energy + F(2, b-1)*qnorm >= norm/F(4*b*b)

print(json.dumps({
    "reviewer": "OpenAI ChatGPT GPT-6 Astra Pro /root/acceptance_audit",
    "kind": "exact finite internal AI verification",
    "native_geometry": geometry,
    "constant_checks": constant_checks,
    "noncommuting_rational_su2_fixture": {
        "b": b, "sites": len(sites), "internal_links": len(links),
        "internal_plaquettes": len(plaquettes), "colour_fields": len(fields),
        "nonzero_curvature_inside_cap": True,
        "all_tree_edge_and_path_chord_bounds": True,
        "all_rayleigh_form_bounds": True,
    },
    "excluded": ["physical gauge integration", "all-cutoff induction", "formal kernel proof", "score credit"],
}, indent=2))
