#!/usr/bin/env python3
"""Exact finite checks for Cliff40-02, Issue 136.

Author: ChatGPT, GPT-6 Astra Pro, task_map_audit agent.
Human operator: Li Botao. Standard library only; no floating point arithmetic.
The proof of the all-volume obstruction is in thermal_centered_obstruction.md.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import hashlib
import json


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(t, a):
    return [[t * x for x in r] for r in a]


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def rotation(t):
    """Adjoint of U=((1-t^2) I+2t i sigma_3)/(1+t^2)."""
    a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    c, s = a*a-b*b, 2*a*b
    # U sigma_1 U^dagger = c sigma_1 - s sigma_2 in N15 convention.
    r = [[c, s, F(0)], [-s, c, F(0)], [F(0), F(0), F(1)]]
    assert mul(r, transpose(r)) == eye(3)
    return r, c


def shortest_paths(r):
    steps = [(j, 1 if v > 0 else -1) for j, v in enumerate(r) if v]
    return list(permutations(steps))


def path_hits(path, edge):
    x = [0]*4
    for mu, sign in path:
        y = x.copy()
        y[mu] += sign
        if sign > 0:
            hit = (tuple(x), mu) == edge
        else:
            hit = (tuple(y), mu) == edge
        if hit:
            return sign
        x = y
    return 0


def trace_witness():
    endpoints = list(product((-1, 0, 1), repeat=4))
    internal = ((0, 0, 0, 0), 1)
    boundary = ((0, 1, 0, 0), 1)
    # Each raw Q endpoint has coefficient 1/9. Spin multiplicity is 4.
    paths_total = 0
    touched = Counter()
    records = []
    for t in [F(0), F(1, 100), F(1, 10), F(1, 2), F(1)]:
        rmat, cosine = rotation(t)
        gram_inside = F(0)
        gram_boundary = F(0)
        for r in endpoints:
            paths = shortest_paths(r)
            if t == 0:
                paths_total += len(paths)
            hit_inside = sum(path_hits(path, internal) != 0 for path in paths)
            hit_boundary = sum(path_hits(path, boundary) != 0 for path in paths)
            assert hit_boundary == 0
            if t == 0 and hit_inside:
                touched[sum(abs(v) for v in r)] += 1
            expected = F(1, sum(abs(v) for v in r)) if r[1] == 1 else F(0)
            assert F(hit_inside, len(paths)) == expected
            p = F(hit_inside, len(paths))
            inside = add(scale(1-p, eye(3)), scale(p, rmat))
            outside = eye(3)
            gram_inside += F(4, 81)*trace(mul(inside, transpose(inside)))
            gram_boundary += F(4, 81)*trace(mul(outside, transpose(outside)))
        deficit = gram_boundary - gram_inside
        assert gram_boundary == 12
        assert deficit == F(272, 243)*(1-cosine)
        assert deficit == F(2176, 243)*t*t/(1+t*t)**2
        records.append({"cayley_parameter": str(t), "adjoint_cosine": str(cosine),
                        "spin_color_gram_inside": str(gram_inside),
                        "spin_color_gram_boundary": str(gram_boundary),
                        "trace_deficit": str(deficit),
                        "normalized_pfaffian_subleading_difference_divided_by_b": str(-deficit/2)})
    assert paths_total == 633
    assert dict(touched) == {1: 1, 2: 6, 3: 12, 4: 8}
    assert F(272, 243)*(1-rotation(F(1))[1]) == F(544, 243)
    return {"endpoint_count": len(endpoints), "all_shortest_paths": paths_total,
            "affected_endpoints_by_path_length": dict(sorted(touched.items())),
            "all_four_spin_and_three_color_coordinates": True,
            "records": records}


def act(s, x):
    perm, signs = s
    y = [0]*4
    for i in range(4):
        y[perm[i]] = signs[i]*x[i]
    return tuple(y)


def affine(s, a, x):
    return tuple(v+w for v, w in zip(act(s, x), a))


def compose(s, t):
    p, e = s
    q, f = t
    return tuple(p[q[i]] for i in range(4)), tuple(f[i]*e[q[i]] for i in range(4))


def seam(x, mu, sign, n):
    if mu != 0:
        return 1
    return -1 if (x[0] % n == (n-1 if sign == 1 else 0)) else 1


def parity_sign(integer):
    return -1 if integer % 2 else 1


def seam_checks():
    n = 6
    thermal = [(p, e) for p in permutations(range(4)) if p[0] == 0
               for e in product((-1, 1), repeat=4)]
    full = [(p, e) for p in permutations(range(4)) for e in product((-1, 1), repeat=4)]
    assert len(thermal) == 96 and len(full) == 384
    # Spin-structure character evaluated on the four winding generators.
    for s in full:
        preserved = all((act(s, tuple(int(j == i) for j in range(4)))[0] % 2)
                        == int(i == 0) for i in range(4))
        assert preserved == (s[0][0] == 0)
    points = list(product((0, 1, n-1), repeat=4))
    translations = [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0),
                    (5, 0, 0, 0), (5, 1, 2, 3)]
    edge_checks = 0
    for s in thermal:
        for a in translations:
            for x in points:
                phi_x = affine(s, a, x)
                zx = parity_sign(phi_x[0]//n)
                for mu in range(4):
                    y = list(x)
                    y[mu] = (y[mu]+1) % n
                    zy = parity_sign(affine(s, a, y)[0]//n)
                    transported = seam(phi_x, s[0][mu], s[1][mu], n)
                    assert transported == zx*seam(x, mu, 1, n)*zy
                    edge_checks += 1
    cocycles = 0
    a, b = (5, 1, 2, 3), (1, 5, 0, 2)
    for s in thermal:
        for t in thermal:
            st = compose(s, t)
            ab = tuple(u+v for u, v in zip(act(s, b), a))
            for x in points[::9]:
                tx = affine(t, b, x)
                residue = tuple(v % n for v in tx)
                zt = parity_sign(tx[0]//n)
                zs = parity_sign(affine(s, a, residue)[0]//n)
                zst = parity_sign(affine(st, ab, x)[0]//n)
                assert zst == zt*zs
                cocycles += 1
    return {"fine_period": n, "thermal_signed_group": 96, "full_signed_group": 384,
            "seam_edge_equalities": edge_checks, "exact_affine_cocycles": cocycles,
            "time_space_exchange_preserves_fixed_spin_structure": False}


def zadd(a, b):
    return a[0]+b[0], a[1]+b[1]


def zmul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def zscale(t, a):
    return [[zmul(t, v) for v in row] for row in a]


def zmat(a):
    return [[(v, 0) if isinstance(v, int) else v for v in row] for row in a]


def zmatrix_add(a, b):
    return [[zadd(x, y) for x, y in zip(r, s)] for r, s in zip(a, b)]


def zproduct(a, b):
    out = []
    for row in a:
        result = []
        for col in zip(*b):
            values = [zmul(x, y) for x, y in zip(row, col)]
            result.append((sum(v[0] for v in values), sum(v[1] for v in values)))
        out.append(result)
    return out


def clifford_checks():
    one = zmat([[int(i == j) for j in range(4)] for i in range(4)])
    gamma = [zmat([[int(i == j)*(1 if i < 2 else -1) for j in range(4)] for i in range(4)])]
    pauli = [zmat([[0, 1], [1, 0]]), zmat([[0, (0, -1)], [(0, 1), 0]]), zmat([[1, 0], [0, -1]])]
    for sigma in pauli:
        gamma.append([[(0, 0) if (i < 2) == (j < 2) else
                       zmul((0, 1 if i < 2 else -1), sigma[i % 2][j % 2])
                       for j in range(4)] for i in range(4)])
    eps = [[0, 1], [-1, 0]]
    c = zmat([[0 if (i < 2) == (j < 2) else eps[i % 2][j % 2]
               for j in range(4)] for i in range(4)])
    g5 = one
    for g in gamma:
        g5 = zproduct(g5, g)
    for mu in range(4):
        h = zscale((0, 1), zproduct(gamma[mu], g5))
        assert zproduct(h, h) == one
        assert zproduct(zproduct(transpose(h), c), h) == c
        assert zproduct(zproduct(h, g5), h) == zscale((-1, 0), g5)
        for nu in range(4):
            assert zproduct(zproduct(h, gamma[nu]), h) == zscale((-1 if mu == nu else 1, 0), gamma[nu])
    for mu, nu in combinations(range(4), 2):
        h = zscale((0, 1), zproduct(zmatrix_add(gamma[mu], zscale((-1, 0), gamma[nu])), g5))
        # sqrt(2) is cleared, keeping every check over Gaussian integers.
        assert zproduct(h, h) == zscale((2, 0), one)
        assert zproduct(zproduct(transpose(h), c), h) == zscale((2, 0), c)
        assert zproduct(zproduct(h, g5), h) == zscale((-2, 0), g5)
        for rho in range(4):
            image = nu if rho == mu else mu if rho == nu else rho
            assert zproduct(zproduct(h, gamma[rho]), h) == zscale((2, 0), gamma[image])
    return {"reflection_generators": 4, "transposition_generators": 6,
            "charge_congruence": True, "axial_pseudoscalar_law": True,
            "spin_matrices_are_exact_gaussian_integers_after_clearing_sqrt2": True}


def tensor_checks():
    thermal = [(p, e) for p in permutations(range(4)) if p[0] == 0 for e in product((-1, 1), repeat=4)]
    full = [(p, e) for p in permutations(range(4)) for e in product((-1, 1), repeat=4)]
    mass = [()] + list(combinations(range(4), 3)) + [tuple(range(4))]
    derivative = [(a, r) for a in list(combinations(range(4), 1))+list(combinations(range(4), 2)) for r in range(4)]
    planes = list(combinations(range(4), 2))
    gauge = [(planes[i], planes[j]) for i in range(6) for j in range(i, 6)]
    # Independent mirrors force each axis occurrence count to be even.
    keep_mass = [a for a in mass if all(a.count(i) % 2 == 0 for i in range(4))]
    keep_der = [(a, r) for a, r in derivative if all((a.count(i)+int(r == i)) % 2 == 0 for i in range(4))]
    keep_gauge = [(a, b) for a, b in gauge if all((a.count(i)+b.count(i)) % 2 == 0 for i in range(4))]
    assert keep_mass == [()]
    assert keep_der == [((i,), i) for i in range(4)]
    assert keep_gauge == [(p, p) for p in planes]
    for p, e in thermal:
        for a, b in keep_gauge:
            pa, pb = tuple(sorted(p[i] for i in a)), tuple(sorted(p[i] for i in b))
            assert (0 in a) == (0 in pa)
            assert pa == pb
    def orbits(items, group, action):
        unseen, result = set(items), []
        while unseen:
            x = min(unseen)
            orbit = {action(x, p) for p, _ in group}
            assert orbit <= unseen
            unseen -= orbit
            result.append(sorted(orbit))
        return result
    der_thermal = orbits(range(4), thermal, lambda x, p: p[x])
    gauge_thermal = orbits(planes, thermal, lambda x, p: tuple(sorted(p[i] for i in x)))
    assert list(map(len, der_thermal)) == [1, 3]
    assert list(map(len, gauge_thermal)) == [3, 3]
    assert len(orbits(range(4), full, lambda x, p: p[x])) == 1
    assert len(orbits(planes, full, lambda x, p: tuple(sorted(p[i] for i in x)))) == 1
    return {"conservative_tensor_dimensions": {"vacuum": 1, "mass": 6, "one_derivative": 40, "gauge_quadratic": 21},
            "thermal_tensor_dimensions": {"vacuum": 1, "mass": 1, "one_derivative": 2, "gauge_quadratic": 2},
            "full_signed_tensor_dimension": 4, "thermal_derivative_orbits": der_thermal,
            "thermal_gauge_orbits": gauge_thermal,
            "note": "Rechecks existing counts by mirror equations and permutation orbits, without deleting any field or source."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"task": "cliff40-02", "issue": 136, "route": "wilson_majorana",
              "input_main": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
              "arithmetic": "exact integers and fractions only",
              "trace_obstruction": trace_witness(), "thermal_seams": seam_checks(),
              "spin_and_axial_covariance": clifford_checks(), "local_tensor_constraints": tensor_checks(),
              "scope": {"all_volume_proof_in_note": True, "full_determinant_computed": False,
                        "fixed_tuned_mass_noninvariance_claimed": False,
                        "october_rep_admission_proved": False, "lean_build_run": False},
              "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    text = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
