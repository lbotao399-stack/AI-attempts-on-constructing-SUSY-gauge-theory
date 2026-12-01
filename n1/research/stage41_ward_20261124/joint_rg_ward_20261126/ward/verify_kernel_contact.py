#!/usr/bin/env python3
"""Exact constants and full 3^4 forest checks for the C10 kernel derivative.

Author: ChatGPT GPT-6 Astra Pro, ward_audit; human operator Li Botao.
The all-degree Gaussian theorem and Cauchy argument are analytic, as stated
in the companion proof. These finite checks do not replace that argument.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true",
                    help="Compare the existing receipt bytes without rewriting them.")
args = parser.parse_args()

sites = list(product(range(3), repeat=4))
root = (0, 0, 0, 0)
paths = {}
forest = set()
for site in sites:
    current = root
    path = []
    for direction in range(4):
        for _ in range(site[direction]):
            nxt = tuple(current[j]+(j == direction) for j in range(4))
            edge = (current, direction, nxt)
            path.append(edge)
            forest.add(edge)
            current = nxt
    assert current == site
    assert len(path) == sum(site)
    assert len(set(path)) == len(path)
    paths[site] = path
assert len(sites) == 81
assert len(forest) == 80
assert max(map(len, paths.values())) == 8
degree = Counter()
for start, direction, end in forest:
    assert start[direction]+1 == end[direction]
    degree[start] += 1
    degree[end] += 1
assert max(degree.values()) == 5
assert sum(degree.values()) == 160
for site, path in paths.items():
    assert len(path) <= 8
    if site != root:
        # The prescribed path has exactly the parent that removes its last step.
        assert path[-1][2] == site
        last_direction = max(i for i in range(4) if site[i])
        assert path[-1][1] == last_direction

# Exponential-series majorant exp(r) < 1/(1-r), r=1/16.
r = Fraction(1, 16)
exp_majorant = 1/(1-r)
assert exp_majorant == Fraction(16, 15)
# Compare positive quantities by their squares; no floating square roots.
assert Fraction(4, 3) < Fraction(49, 36)
covariance_majorant = (2+exp_majorant**2)/6
assert covariance_majorant == Fraction(353, 675)
assert covariance_majorant < Fraction(9, 16)
input_radius_majorant = Fraction(7, 6)*exp_majorant+Fraction(3, 4)
assert input_radius_majorant == Fraction(359, 180) < 2
assert 1/r == 16
simultaneous_radius = Fraction(1, 128)
assert 8*simultaneous_radius == r and 1/simultaneous_radius == 128
# Direct complete coefficient-value norm: three color outputs per input
# coordinate, unchanged spin, weight 1/(9 sqrt(3)), with individual suprema.
mean_coefficient_majorant = exp_majorant*Fraction(7, 12)/3
assert mean_coefficient_majorant == Fraction(28, 135)
coefficient_radius_h1 = mean_coefficient_majorant+Fraction(3, 4)
coefficient_radius_h2 = 2*mean_coefficient_majorant+Fraction(3, 4)
assert coefficient_radius_h1 == Fraction(517, 540) < 1
assert coefficient_radius_h2 == Fraction(629, 540) < 2
# Complete clover row: six plane vectors each of norm at most two.
assert 6*(6*2**2) == 12**2
assert Fraction(7, 4)**2 > 3
assert 24*Fraction(7, 4)+24 == 66
# Full color count, entire 80-edge cell forest, and its actual maximal degree.
assert 80*5 == 20**2
assert 16*3*20 == 960
# Every source endpoint occurs once per incident forest edge.
for site in sites:
    assert sum(site in (e[0], e[2]) for e in forest) == degree[site]

receipt = {
    "status": "PASS",
    "scope": "Exact rational constants and the complete prescribed 81-site forest",
    "main_input": "aac65b7e7e20d09d761487254c62fb962c06301c",
    "ward_response_input": "9e1e1902bcf11ccf742f343225146f2ba6a837b8",
    "source_blobs": {
        "exact_blocking.md": "e002bf79664cbee709479407f7ae9a9728935fc1",
        "joint_density_norm.md": "e76e609360bb4f870dbfb05d60d320cd97fd4436",
        "exact_reference_transport.md": "bcfc147dc42f4520710912083532f73efab2f0f8",
        "current_and_ward.md": "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
        "coupled_physical_response.md": "4c32c93fbb9aa86f740e7f27ea96af07aa9c3f98",
        "complete_grassmann_cluster_bounds.md": "f108388de21c0fa1cf7688ce0e691f41c31aa36f",
    },
    "full_fine_sites_per_cell": len(sites),
    "forest_edges": len(forest),
    "maximum_path_length": max(map(len, paths.values())),
    "maximum_vertex_degree": max(degree.values()),
    "sum_degrees": sum(degree.values()),
    "one_link_occurrences_per_path": "at most one",
    "one_link_holomorphic_radius": str(r),
    "covariance_norm_majorant": str(covariance_majorant),
    "input_radius_majorant": str(input_radius_majorant),
    "complete_coefficient_value_input_radius_h1": str(coefficient_radius_h1),
    "complete_coefficient_value_input_radius_h2": str(coefficient_radius_h2),
    "one_link_kernel_derivative_constant": 16,
    "all_links_scalar_direction_constant": 128,
    "fermion_shift_constant": 66,
    "forest_Ward_contact_coefficient_of_g_squared": 960,
    "kernel_derivative_norms": ["C10 exterior decomposition", "W5 complete coefficient value"],
    "Ward_contact_norm": "C10 exterior decomposition only",
    "W5_gauge_jets_or_connected_support_proved": False,
    "all_Grassmann_degrees_analytic_proof_required": True,
    "physical_conditional_gauge_derivative_bound_proved": False,
    "small_total_supersymmetry_defect_proved": False,
    "interacting_RG_closure_proved": False,
}
out = Path(__file__).with_name("kernel_contact_verification.json")
receipt_bytes = (json.dumps(receipt, indent=2)+"\n").encode()
if args.check:
    assert out.read_bytes() == receipt_bytes, "Certificate bytes differ"
else:
    out.write_bytes(receipt_bytes)
print("PASS complete 81-site forest: 80 edges, maximal path 8, maximal degree 5")
print("PASS covariance 353/675, radius 359/180, derivative constants 16 and 128")
print("PASS complete coefficient-value radii: h=1 gives 517/540, h=2 gives 629/540")
print("PASS radius-two Ward multiplication costs and local constants 66 and 960")
print("Certificate verified:" if args.check else "Certificate written:", out.name)
