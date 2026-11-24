"""Exact geometry and symbolic mixed coefficient for the product-reference test.

This checks a complete 6^4 periodic fine lattice, its 3^4 cell forests,
every oriented positive plaquette, and every normalized-kernel path.
It certifies the stated finite geometry and trigonometric identity only.
The analytic Pfaffian and uniformity estimates are in the proof note.
"""

from fractions import Fraction
import importlib.util
from itertools import combinations, product
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "stage35_20261124/quartic/verify_nonabelian_fillings.py"
SPEC = importlib.util.spec_from_file_location("input_word_operations", SOURCE)
WORDS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(WORDS)

PERIOD = 6
SITES = tuple(product(range(PERIOD), repeat=4))
COARSE = tuple(product(range(2), repeat=4))
E = ((2, 1, 1, 0), 0)
F = ((3, 1, 1, 0), 1)


def move(site, axis, step=1):
    result = list(site)
    result[axis] = (result[axis] + step) % PERIOD
    return tuple(result)


def quotient_edge(edge):
    site, axis = edge
    return tuple(v % PERIOD for v in site), axis


def path_edges(steps, start):
    point = start
    result = []
    for step in steps:
        axis = abs(step) - 1
        if step > 0:
            result.append(((point, axis), 1))
            point = move(point, axis)
        else:
            point = move(point, axis, -1)
            result.append(((point, axis), -1))
    return result, point


def main():
    forest = set()
    for site in WORDS.CELL:
        if any(site):
            axis = max(i for i in range(4) if site[i])
            forest.add((WORDS.move(site, axis, -1), axis))
    assert len(forest) == 80

    def is_forest(edge):
        site, axis = edge
        return (tuple(v % 3 for v in site), axis) in forest

    assert not is_forest(E) and not is_forest(F)
    assert tuple(v // 3 for v in E[0]) != tuple(v // 3 for v in F[0])

    common = []
    e_count = f_count = 0
    for site in SITES:
        for mu, nu in combinations(range(4), 2):
            edges = [
                ((site, mu), 1),
                ((move(site, mu), nu), 1),
                ((move(site, nu), mu), -1),
                ((site, nu), -1),
            ]
            edge_set = {edge for edge, sign in edges}
            e_count += E in edge_set
            f_count += F in edge_set
            if E in edge_set and F in edge_set:
                common.append({
                    "base": list(site), "directions": [mu, nu],
                    "e_sign": next(s for e, s in edges if e == E),
                    "f_sign": next(s for e, s in edges if e == F),
                })
    assert e_count == f_count == 6
    assert common == [{"base": [2, 1, 1, 0], "directions": [0, 1],
                       "e_sign": 1, "f_sign": 1}]

    paths = 0
    kernel_edges = []
    for cell in COARSE:
        root = tuple(3 * v for v in cell)
        for mu in range(4):
            supports = set()
            for offset in WORDS.CELL:
                word = (WORDS.tree_path(offset) + [mu + 1] * 3
                        + [-s for s in reversed(WORDS.tree_path(offset))])
                edges, end = path_edges(word, root)
                expected = move(root, mu, 3)
                assert end == expected
                nonforest = [(edge, sign) for edge, sign in edges
                             if not is_forest(edge)]
                assert all(edge[1] == mu for edge, sign in nonforest)
                supports.update(edge for edge, sign in nonforest)
                paths += 1
            assert not ({E, F} <= supports)
            kernel_edges.append({"cell": list(cell), "direction": mu,
                                 "contains_e": E in supports,
                                 "contains_f": F in supports})
    assert paths == 16 * 4 * 81 == 5184

    g, a, b = sp.symbols("g a b", real=True)
    mixed = 4 * (sp.cos(g*a/2) + sp.cos(g*b/2)
                 - sp.cos(g*(a+b)/2) - 1)
    diagonal = mixed.subs({a: 1, b: 1})
    claimed = 8 * sp.cos(g/2) * (1 - sp.cos(g/2))
    assert sp.trigsimp(diagonal - claimed) == 0
    assert sp.limit(diagonal / g**2, g, 0) == 1
    assert sp.diff(mixed, a, b).subs({a: 0, b: 0}) == g**2

    lower = 8 * Fraction(7, 8) * (Fraction(1, 8) - Fraction(1, 384))
    assert lower == Fraction(329, 384)
    after_pfaffian = lower / 2
    assert after_pfaffian == Fraction(329, 768)
    all_positive_support_exponents_upper = Fraction(1, 3)
    assert after_pfaffian > all_positive_support_exponents_upper

    certificate = {
        "passed": True,
        "scope": "Finite exact geometry and symbolic mixed coefficient; no analytic proof is certified by this program",
        "input_commit": "3a1ef24ce9aa14136449c3935b159c9be1332f9c",
        "fine_periods": [6, 6, 6, 6],
        "fine_sites": len(SITES),
        "cell_count": len(COARSE),
        "forest_links_per_cell": len(forest),
        "nonforest_links_per_cell": 4 * 81 - len(forest),
        "first_edge": {"site": list(E[0]), "direction": E[1]},
        "second_edge": {"site": list(F[0]), "direction": F[1]},
        "plaquettes_checked": len(SITES) * 6,
        "common_plaquettes": common,
        "kernel_paths_checked": paths,
        "kernel_blocks_checked": len(kernel_edges),
        "kernel_blocks_containing_both": 0,
        "mixed_gauge_numerator": str(claimed),
        "mixed_free_coefficient": "1",
        "finite_coupling_gauge_lower": str(lower),
        "after_stated_pfaffian_bound_lower": str(after_pfaffian),
        "all_weak_upper_bound_for_every_positive_b": str(all_positive_support_exponents_upper),
    }
    target = HERE / "cross_cell_compensator_certificate.json"
    target.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(certificate, indent=2))


if __name__ == "__main__":
    main()
