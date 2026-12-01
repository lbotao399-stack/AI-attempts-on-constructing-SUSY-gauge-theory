#!/usr/bin/env python3
"""Exact full-path checks for grouped-history probability and signed bounds.

No SU(2) integration is replaced by these finite checks. The execution verifies
the declared finite noncommuting path identities, rational constants, Haar
formulas, and symbolic normalization arithmetic. Analytic uniformity is the
written theorem with separately pinned input proofs.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json
import sympy as sp

IDENTITY = (1, 0)

def multiply(left, right):
    sl, il = left
    sr, ir = right
    if il == 0:
        return sl * sr, ir
    if ir == 0:
        return sl * sr, il
    if il == ir:
        return -sl * sr, 0
    sign = 1 if (il, ir) in ((1, 2), (2, 3), (3, 1)) else -1
    return sign * sl * sr, 6 - il - ir

def inverse(value):
    sign, axis = value
    return sign if axis == 0 else -sign, axis

def inner(left, right):
    return left[0] * right[0] if left[1] == right[1] else 0

def chord_squared(left, right):
    return 2 - 2 * inner(left, right)

def shifted(site, axis, amount, period):
    result = list(site)
    result[axis] = (result[axis] + amount) % period
    return tuple(result)

def link(site, axis, salt):
    index = sum((i + 2) * x + (i + 1) * x*x for i, x in enumerate(site))
    basis = (index + 3 * axis + salt) % 4
    sign = -1 if (sum((i + 1) * x for i, x in enumerate(site)) + axis + salt) % 3 == 0 else 1
    return sign, basis

def ordered_path(start, steps, period, salt):
    value = IDENTITY
    site = start
    for axis in steps:
        value = multiply(value, link(site, axis, salt))
        site = shifted(site, axis, 1, period)
    return value, site

def averaged_path(root, direction, offset, period, salt):
    connector = [axis for axis in range(4) for _ in range(offset[axis])]
    first, start = ordered_path(root, connector, period, salt)
    straight, end = ordered_path(start, [direction]*3, period, salt)
    next_root = shifted(root, direction, 3, period)
    last, expected_end = ordered_path(next_root, connector, period, salt)
    assert end == expected_end
    return multiply(multiply(first, straight), inverse(last))

def real_plus_radical_nonnegative(real_part, radicand, radical_factor):
    """Exact sign test for real_part + radical_factor*sqrt(radicand)."""
    assert radicand >= 0 and radical_factor >= 0
    return real_part >= 0 or radical_factor**2 * radicand >= real_part**2

def check_complete_step(period, salt):
    coarse = period // 3
    offsets = list(product(range(3), repeat=4))
    full_path_count = 0
    exact_edge_tests = 0
    noncommuting_plaquettes = 0
    for a in ((1, 1), (1, 2), (1, 3)):
        for b in ((1, 1), (1, 2), (1, 3)):
            if multiply(a, b) != multiply(b, a):
                noncommuting_plaquettes += 1
    assert noncommuting_plaquettes == 6
    wilson = 0
    plaquettes = 0
    for site in product(range(period), repeat=4):
        for mu in range(4):
            for nu in range(mu+1, 4):
                p = multiply(link(site, mu, salt),
                             link(shifted(site, mu, 1, period), nu, salt))
                p = multiply(p, inverse(link(shifted(site, nu, 1, period), mu, salt)))
                p = multiply(p, inverse(link(site, nu, salt)))
                wilson += 2 * chord_squared(IDENTITY, p)
                plaquettes += 1
    for coarse_root in product(range(coarse), repeat=4):
        root = tuple(3*x for x in coarse_root)
        for mu in range(4):
            paths = [averaged_path(root, mu, offset, period, salt) for offset in offsets]
            thin, thin_end = ordered_path(root, [mu]*3, period, salt)
            assert thin_end == shifted(root, mu, 3, period)
            assert paths[0] == thin
            outgoing = link(coarse_root, mu, salt+1)
            mean = [Fraction(0) for _ in range(4)]
            for sign, axis in paths:
                mean[axis] += Fraction(sign, 81)
            norm_square = sum(v*v for v in mean)
            assert 0 <= norm_square <= 1
            q = outgoing[0] * mean[outgoing[1]]
            d = sum(Fraction(chord_squared(path, thin), 81) for path in paths)
            # Exact edge inequality, using the smaller classical transition
            # 4(sqrt(det M)-q), which the actual normalized V_g dominates.
            real_part = 4*d - 4*q - chord_squared(outgoing, thin)
            assert real_plus_radical_nonnegative(real_part, norm_square, Fraction(4))
            # All nonzero and zero means are permitted by the scalar identity.
            mean_distance = sum((Fraction(outgoing[0] if outgoing[1] == a else 0)-mean[a])**2 for a in range(4))
            assert mean_distance == 1 + norm_square - 2*q
            full_path_count += len(paths)
            exact_edge_tests += 1
    return {
        "fine_period_each_direction": period,
        "all_fine_gauge_links": 4*period**4,
        "all_fine_plaquettes": plaquettes,
        "actual_ordered_81_path_products": full_path_count,
        "complete_outgoing_edge_tests": exact_edge_tests,
        "exact_Wilson_energy_of_full_noncommuting_test_field": wilson,
    }

def canceled_mean_paths():
    # Actual periodic axial links: direction2 at x1=0,1,2 has phase
    # 2*pi*(0,1,-1)/9; all other links are identity. These commute for
    # this distinct zero-mean test, but every original path is evaluated.
    def phase_link(site, axis):
        return (0, 1, -1)[site[1]] if axis == 2 else 0
    def phase_path(start, steps):
        value = 0
        site = start
        for axis in steps:
            value += phase_link(site, axis)
            site = shifted(site, axis, 1, 3)
        return value % 9, site
    residues = []
    for offset in product(range(3), repeat=4):
        steps = [a for a in range(4) for _ in range(offset[a])]
        first, start = phase_path((0, 0, 0, 0), steps)
        straight, end = phase_path(start, [2]*3)
        last, last_end = phase_path((0, 0, 0, 0), steps)
        assert end == last_end
        residues.append((first+straight-last) % 9)
    counts = Counter(residues)
    assert counts == {0: 27, 3: 27, 6: 27}
    assert sp.simplify(1+2*sp.cos(2*sp.pi/3)) == 0
    return {str(k): v for k, v in sorted(counts.items())}

def main():
    history_constant = 27**4 * 48 * 448 * Fraction(189**2, 2)
    assert history_constant == 204111709788672
    assert 28*history_constant + 1 == 5715127874082817
    grouping = []
    for k in (1, 2, 3, 64):
        v0 = 81**k
        edges = sum(4*81**(k-i) for i in range(1, k+1))
        integrated = sum(4*81**(k-i) for i in range(k))
        assert edges == Fraction(v0-1, 20)
        assert integrated == Fraction(81*(v0-1), 20)
        assert 12*v0 + 3*edges == Fraction(243*v0-3, 20)
        assert 3*integrated == Fraction(243*(v0-1), 20)
        old_ck = 3408*48*k*2706**(k-1)+54
        linear_ck = 1704*k*history_constant
        ck = min(old_ck, linear_ck)
        assert ck <= old_ck and ck <= linear_ck
        grouping.append({
            "k": k, "terminal_sites": 1, "starting_sites": str(v0),
            "kernel_edges": str(edges), "integrated_conditional_links": str(integrated),
            "full_inverse_g_power": str(12*v0+3*edges),
            "conditional_inverse_g_power": str(3*integrated),
            "nested_forest_chord_constant": str(ck),
            "older_nested_forest_chord_constant": str(old_ck),
            "new_linear_nested_forest_chord_constant": str(linear_ck),
        })
    g, u, t = sp.symbols("g u t", positive=True)
    haar = sp.simplify(2/sp.pi*sp.integrate(sp.sin(u)**2, (u, 0, g/2)))
    assert sp.simplify(haar-(g-sp.sin(g))/(2*sp.pi)) == 0
    quadratic_slack = sp.expand(1+t/2+t*t/8-t)
    assert sp.expand(quadratic_slack-((t-2)**2+4)/8) == 0
    n, m, lattice_sum, k, ck, c, pflat, emax = sp.symbols(
        "n M S1 k Ck c p_flat Emax", positive=True)
    coefficient = 8*n*m**(n-1)*lattice_sum*sp.sqrt(k*ck/c)*(1+2*sp.sqrt(emax))
    threshold = c*pflat**2/(256*n**2*m**(2*n-2)*lattice_sum**2*k*ck*(1+2*sp.sqrt(emax))**2)
    assert sp.simplify(coefficient*sp.sqrt(threshold)-pflat/2) == 0
    a, err = sp.symbols("a err", positive=True)
    assert sp.simplify((a+err)/(a-err)-3 - (4*err-2*a)/(a-err)) == 0
    cases = [check_complete_step(3, 7), check_complete_step(9, 11)]
    report = {
        "status": "passed",
        "scope": "Exact finite full-path tests and analytic-constant arithmetic; not a probability simulation or proof of uniform analytic estimates",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro; coordinating agent",
        "history_constant": str(history_constant),
        "bad_history_barrier_denominator": str(28*history_constant+1),
        "grouping_counts": grouping,
        "noncommuting_full_path_cases": cases,
        "all_path_products_checked": sum(x["actual_ordered_81_path_products"] for x in cases),
        "all_fine_plaquettes_checked": sum(x["all_fine_plaquettes"] for x in cases),
        "exact_canceled_81_path_mean_residue_counts": canceled_mean_paths(),
        "exact_Haar_ball_integral": str(haar),
        "logarithm_majorant_quadratic_slack": str(quadratic_slack),
        "signed_conditional_coupling_threshold_yields_exact_error": "p_flat/2",
        "all_original_link_directions_and_81_paths_kept": True,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    destination = Path(__file__).with_name("grouped_history_certificate.json")
    destination.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print(json.dumps(report, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()

