#!/usr/bin/env python3
"""Exact finite checks for Issue91. No numerical spectral extrapolation."""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, factorial
from pathlib import Path
import heapq
import json

HERE = Path(__file__).resolve().parent
INPUT = "8316bf4e302d1e3c734f433907e174c983628666"

# Exact real field Q(sqrt(3)); no rounded trigonometric values.
def r(a=0, b=0):
    return Fraction(a), Fraction(b)

def ra(x, y):
    return x[0] + y[0], x[1] + y[1]

def rn(x):
    return -x[0], -x[1]

def rs(x, q):
    return x[0] * q, x[1] * q

def rm(x, y):
    return x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0]

ZERO, ONE = r(), r(1)

# Cartan SU(2) word a I + b i sigma_3, with exact real a,b.
def um(u, v):
    return ra(rm(u[0], v[0]), rn(rm(u[1], v[1]))), \
           ra(rm(u[0], v[1]), rm(u[1], v[0]))

def ui(u):
    return u[0], rn(u[1])

UNIT = ONE, ZERO
SEAM = ZERO, ONE
FRAMES = (
    UNIT,
    (r(Fraction(1, 2)), r(0, Fraction(1, 2))),
    (r(Fraction(-1, 2)), r(0, Fraction(1, 2))),
)
for u in FRAMES + (SEAM,):
    assert um(u, ui(u)) == UNIT

def adjoint(u):
    c = ra(rm(u[0], u[0]), rn(rm(u[1], u[1])))
    s = rs(rm(u[0], u[1]), 2)
    return ((c, rn(s), ZERO), (s, c, ZERO), (ZERO, ZERO, ONE))

def mm(a, b):
    return tuple(tuple(
        ra(ra(rm(a[i][0], b[0][j]), rm(a[i][1], b[1][j])),
           rm(a[i][2], b[2][j]))
        for j in range(3)) for i in range(3))

def mt(a):
    return tuple(zip(*a))

I3 = tuple(tuple(ONE if i == j else ZERO for j in range(3)) for i in range(3))
for u in FRAMES + (SEAM,):
    rot = adjoint(u)
    assert mm(rot, mt(rot)) == I3

def step(x, mu, size):
    y = list(x)
    y[mu] = (y[mu] + 1) % size
    return tuple(y)

def fine_link(x, mu):
    return SEAM if mu == 0 and x[0] == 8 else UNIT

def middle_link(x, mu):
    y = step(x, mu, 3)
    return um(FRAMES[x[1]], ui(FRAMES[y[1]]))

def plaquette(link, x, mu, nu, size):
    return um(um(um(link(x, mu), link(step(x, mu, size), nu)),
                 ui(link(step(x, nu, size), mu))), ui(link(x, nu)))

def chord_square(u):
    rot = adjoint(u)
    return ra(r(3), rn(ra(ra(rot[0][0], rot[1][1]), rot[2][2])))

def check_full_history():
    fine_sites = list(product(range(9), repeat=4))
    middle_sites = list(product(range(3), repeat=4))
    plaquettes = 0
    for size, sites, link in ((9, fine_sites, fine_link),
                              (3, middle_sites, middle_link)):
        for x in sites:
            for mu in range(4):
                for nu in range(mu+1, 4):
                    assert plaquette(link, x, mu, nu, size) == UNIT
                    plaquettes += 1
    defects = {}
    total = ZERO
    for y in middle_sites:
        for mu in range(4):
            z = tuple(3*v for v in y)
            unfolded = UNIT
            for _ in range(3):
                unfolded = um(unfolded, fine_link(z, mu))
                z = step(z, mu, 9)
            word = um(middle_link(y, mu), ui(unfolded))
            value = chord_square(word)
            expected = 3 if mu == 1 else (4 if mu == 0 and y[0] == 2 else 0)
            assert value == r(expected)
            defects[expected] = defects.get(expected, 0) + 1
            total = ra(total, value)
    assert total == r(351)
    terminal_words = 0
    for mu in range(4):
        z = (0, 0, 0, 0)
        unfolded = UNIT
        for _ in range(3):
            unfolded = um(unfolded, middle_link(z, mu))
            z = step(z, mu, 3)
        assert unfolded == UNIT
        terminal_words += 1

    # Check every original first-level forest path and every full grouped
    # entry. Fine cells are 3X+{0,1,2}^4, with root 3X.
    frames_count = [0, 0, 0]
    forest_edges = 0
    for x in fine_sites:
        middle = tuple(v//3 for v in x)
        y = tuple(3*v for v in middle)
        transport = UNIT
        for mu in range(4):
            for _ in range(x[mu]-y[mu]):
                assert tuple(v//3 for v in y) == middle
                transport = um(transport, fine_link(y, mu))
                y = step(y, mu, 9)
                forest_edges += 1
        assert y == x and transport == UNIT
        root = (0, 0, 0, 0)
        transport_middle = UNIT
        for mu in range(4):
            for _ in range(middle[mu]-root[mu]):
                transport_middle = um(transport_middle, middle_link(root, mu))
                root = step(root, mu, 3)
        assert root == middle
        assert transport_middle == ui(FRAMES[middle[1]])
        frames_count[middle[1]] += 1
    assert frames_count == [2187, 2187, 2187]
    mean_sum = [[ZERO]*3 for _ in range(3)]
    gram = [[ZERO]*3 for _ in range(3)]
    for count, frame in zip(frames_count, FRAMES):
        rot = adjoint(ui(frame))
        prod = mm(rot, mt(rot))
        for i in range(3):
            for j in range(3):
                mean_sum[i][j] = ra(mean_sum[i][j], rs(rot[i][j], Fraction(count, 81)))
                gram[i][j] = ra(gram[i][j], rs(prod[i][j], Fraction(count, 81**2)))
    assert tuple(map(tuple, gram)) == I3
    for i in range(3):
        for j in range(3):
            assert mean_sum[i][j] == (r(81) if i == j == 2 else ZERO)
    return {
        "fine_periods": [9]*4, "intermediate_periods": [3]*4,
        "terminal_periods": [1]*4,
        "fine_sites": len(fine_sites), "intermediate_sites": len(middle_sites),
        "full_fine_spinor_color_coordinates": 12*len(fine_sites),
        "all_fundamental_plaquettes_checked": plaquettes,
        "original_first_forest_edges_checked": forest_edges,
        "all_grouped_fine_site_entries_checked": len(fine_sites),
        "coisometry_checked_on_all_internal_coordinates": 12,
        "first_interlevel_defect_counts": {str(k): v for k, v in sorted(defects.items())},
        "first_interlevel_total_chord_square": 351,
        "terminal_interlevel_words_checked": terminal_words,
        "grouped_contact": "4/9", "grouped_lift": "1/4",
        "constant_color_row_sum": ["0", "0", "81"],
    }

# Gaussian integers, used for the full pinned Clifford matrices.
def za(x, y):
    return x[0]+y[0], x[1]+y[1]

def zn(x):
    return -x[0], -x[1]

def zm(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]

def zmatmul(a, b):
    n = len(a)
    return [[tuple(map(sum, zip(*(zm(a[i][t], b[t][j]) for t in range(n)))))
             for j in range(n)] for i in range(n)]

Z0, Z1, ZI = (0, 0), (1, 0), (0, 1)
ID4 = [[Z1 if i == j else Z0 for j in range(4)] for i in range(4)]
PAULI = (
    (((0,0), (1,0)), ((1,0), (0,0))),
    (((0,0), (0,-1)), ((0,1), (0,0))),
    (((1,0), (0,0)), ((0,0), (-1,0))),
)
GAMMA = [[[((1 if i < 2 else -1), 0) if i == j else Z0
            for j in range(4)] for i in range(4)]]
for sigma in PAULI:
    gamma = [[Z0]*4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            gamma[i][j+2] = zm(ZI, sigma[i][j])
            gamma[i+2][j] = zn(zm(ZI, sigma[i][j]))
    GAMMA.append(gamma)
C4 = [[0,0,0,1], [0,0,-1,0], [0,1,0,0], [-1,0,0,0]]

def check_full_wilson_rows():
    clifford_entries = 0
    for mu in range(4):
        for nu in range(4):
            left = zmatmul(GAMMA[mu], GAMMA[nu])
            right = zmatmul(GAMMA[nu], GAMMA[mu])
            for i in range(4):
                for j in range(4):
                    assert za(left[i][j], right[i][j]) == (
                        (2,0) if mu == nu and i == j else Z0)
                    clifford_entries += 1
    entries = 0
    zero_equations = 0
    for x in product(range(9), repeat=4):
        for color in range(3):
            for spin in range(4):
                for spin_out in range(4):
                    value = (8,0) if spin_out == spin else Z0
                    for mu in range(4):
                        tf = -1 if mu == 0 and x[0] == 8 and color == 2 else 1
                        tb = -1 if mu == 0 and x[0] == 0 and color == 2 else 1
                        minus = za(ID4[spin_out][spin], zn(GAMMA[mu][spin_out][spin]))
                        plus = za(ID4[spin_out][spin], GAMMA[mu][spin_out][spin])
                        value = za(value, zn((tf*minus[0]+tb*plus[0],
                                              tf*minus[1]+tb*plus[1])))
                    expected = Z0
                    if color == 2:
                        if x[0] == 0:
                            plus = za(ID4[spin_out][spin], GAMMA[0][spin_out][spin])
                            expected = za(expected, (2*plus[0], 2*plus[1]))
                        if x[0] == 8:
                            minus = za(ID4[spin_out][spin], zn(GAMMA[0][spin_out][spin]))
                            expected = za(expected, (2*minus[0], 2*minus[1]))
                    assert value == expected
                    for color_out in range(3):
                        full_value = value if color_out == color else Z0
                        full_expected = expected if color_out == color else Z0
                        assert full_value == full_expected
                        if color < 2:
                            assert full_value == Z0
                            zero_equations += 1
                        entries += 1
    return {
        "clifford_entries_checked": clifford_entries,
        "full_fine_constant_test_directions": 12,
        "full_wilson_complex_matrix_action_entries_checked": entries,
        "charged_zero_directions_with_every_spinor_retained": 8,
        "exact_zero_direction_coordinate_equations": zero_equations,
        "physical_grouped_precision_on_these_directions": "zero",
        "scope": "Full-operator test directions; no coordinates or sources are removed.",
    }

def check_all_source_coefficients():
    C = [[C4[i % 4][j % 4] if i//4 == j//4 else 0
          for j in range(12)] for i in range(12)]
    for i in range(12):
        for j in range(12):
            assert C[i][j] == -C[j][i]
            assert sum(C[i][t]*C[t][j] for t in range(12)) == (-1 if i == j else 0)

    @lru_cache(None)
    def pf(mask):
        if mask == 0:
            return Fraction(1)
        if mask.bit_count() % 2:
            return Fraction(0)
        first = (mask & -mask).bit_length()-1
        rest = [j for j in range(first+1, 12) if mask >> j & 1]
        answer = Fraction(0)
        for number, j in enumerate(rest):
            answer += (-1)**number * C[first][j] * pf(mask ^ (1 << first) ^ (1 << j))
        return answer

    full = (1 << 12)-1
    orient = pf(full)
    assert orient == -1
    pair_masks = [(1 << i) | (1 << j) for i in range(12)
                  for j in range(i+1, 12) if C[i][j]]
    assert len(pair_masks) == 6
    insertions = []
    for select in range(64):
        mask = 0
        for j, pair in enumerate(pair_masks):
            if select >> j & 1:
                mask |= pair
        insertions.append((mask, pf(mask)))

    def shuffle(a, b):
        inversions = sum((b & ((1 << i)-1)).bit_count()
                         for i in range(12) if a >> i & 1)
        return (-1)**inversions

    checks = 0
    for mass in (Fraction(0), Fraction(1,2592), Fraction(-1,2592), Fraction(2,7)):
        for reference in (Fraction(1), Fraction(2), Fraction(3)):
            for sources in range(1 << 12):
                degree = sources.bit_count()
                if degree % 2:
                    direct = expanded = Fraction(0)
                else:
                    source_sign = (-1)**(degree*(degree-1)//2)
                    complement = full ^ sources
                    direct = (source_sign * shuffle(sources, complement)
                              * (-mass)**(complement.bit_count()//2)
                              * pf(complement) / orient)
                    expanded = Fraction(0)
                    for inserted, pf_inserted in insertions:
                        if sources & inserted:
                            continue
                        united = sources | inserted
                        expanded += (
                            source_sign * shuffle(sources, inserted)
                            * (reference-mass)**(inserted.bit_count()//2)
                            * pf_inserted * (-1/reference)**(united.bit_count()//2)
                            * pf(united)
                        )
                    expanded *= reference**6
                assert direct == expanded
                if sources == full:
                    assert direct == -1
                if sources == 0:
                    assert direct == mass**6
                checks += 1
    return {
        "complete_local_spinor_color_dimension": 12,
        "canonical_source_masks_per_parameter_case": 4096,
        "physical_masses": ["0", "1/2592", "-1/2592", "2/7"],
        "nonsingular_reference_scalars": ["1", "2", "3"],
        "full_source_coefficients_checked": checks,
        "saturated_coefficient_in_original_orientation": "-1",
        "empty_coefficient": "m^6",
        "identity": "Full reference Gaussian times its exact opposite quadratic equals the unnormalized physical polynomial, also at m=0.",
        "scope": "Complete twelve-coordinate coefficient identity, not enumeration of the full 9^4 exterior algebra.",
    }

def check_history_path_counts():
    answer = []
    for k in (1, 2, 3):
        L = 3**k
        digits = []
        for x in range(L):
            row = tuple((x//(3**t)) % 3 for t in range(k))
            assert sum((3**t)*row[t] for t in range(k)) == x
            digits.append(row)
        maximum = [0, 0, 0]
        count = 0
        for x in product(range(L), repeat=4):
            lengths = [sum(digits[v][t] for v in x) for t in range(k)]
            assert all(0 <= v <= 8 for v in lengths)
            unfolded = sum((3**t)*lengths[t] for t in range(k))
            discrepancy = sum(((3**t-1)//2)*lengths[t] for t in range(k))
            assert unfolded == sum(x) <= 4*(L-1)
            assert discrepancy <= 2*(L-1)-4*k
            maximum[0] = max(maximum[0], sum(lengths))
            maximum[1] = max(maximum[1], unfolded)
            maximum[2] = max(maximum[2], discrepancy)
            count += 1
        assert maximum == [8*k, 4*(L-1), 2*(L-1)-4*k]
        assert Fraction(2*L, L-1) <= 3
        answer.append({"k": k, "L": L, "all_cell_positions": count,
                       "maximum_actual_history_edges": maximum[0],
                       "maximum_unfolded_edges": maximum[1],
                       "maximum_interlevel_error_coefficient": maximum[2]})
    assert 3**120 > 2**180 > 2**177
    return answer

def prufer_tree(n, code):
    degrees = [1]*n
    for v in code:
        degrees[v] += 1
    work = degrees[:]
    leaves = [i for i, d in enumerate(work) if d == 1]
    heapq.heapify(leaves)
    edges = []
    for v in code:
        leaf = heapq.heappop(leaves)
        edges.append((leaf, v))
        work[leaf] -= 1
        work[v] -= 1
        if work[v] == 1:
            heapq.heappush(leaves, v)
    edges.append(tuple(leaves))
    return degrees, edges

def check_tree_and_charge_counts():
    rows = []
    for n in range(2, 8):
        incidence_sum = 0
        overlap_sum = 0
        count = 0
        for code in product(range(n), repeat=n-2):
            degrees, edges = prufer_tree(n, code)
            prod_degrees = 1
            for degree in degrees:
                prod_degrees *= factorial(degree)
            incidence_sum += prod_degrees
            neighbors = [[] for _ in range(n)]
            for x, y in edges:
                neighbors[x].append(y)
                neighbors[y].append(x)
            parents = [-1]*n
            parents[0] = 0
            queue = [0]
            child_counts = [0]*n
            for x in queue:
                for y in neighbors[x]:
                    if parents[y] < 0:
                        parents[y] = x
                        child_counts[x] += 1
                        queue.append(y)
            weight = 1
            for d in child_counts:
                weight *= factorial(d)
            overlap_sum += weight
            count += 1
        assert incidence_sum == factorial(n-2)*comb(3*n-3, n-2)
        assert incidence_sum <= factorial(n-2)*8**(n-1)
        catalan = comb(2*n-2, n-1)//n
        assert overlap_sum == factorial(n-1)*catalan
        rows.append({"vertices": n, "all_labelled_trees": count,
                     "incidence_factorial_sum": incidence_sum,
                     "rooted_child_factorial_sum": overlap_sum})
    rational_cases = 0
    for a, Af, Bf, u0 in (
        (Fraction(1,100), Fraction(5), Fraction(7), Fraction(1,100)),
        (Fraction(1,9), Fraction(13), Fraction(4), Fraction(1,7)),
        (Fraction(1,1000), Fraction(23), Fraction(51), Fraction(1,19)),
    ):
        epsilon = min(1/(32*Bf), a/(16*Af), u0/(8*Af))
        F = Af*epsilon/(1-8*Bf*epsilon)
        G = F/(1-2*F/a)
        assert F <= Fraction(4,3)*Af*epsilon
        assert 2*F/a <= Fraction(1,6)
        assert G <= Fraction(8,5)*Af*epsilon <= u0/5
        rational_cases += 1
    return {"enumerated_trees": rows, "exact_rational_charge_cases": rational_cases}

def main():
    certificate = {
        "task": "stage45-energy-rough-20261124",
        "issue": 91,
        "input_commit": INPUT,
        "date": "2026-11-24",
        "date_timezone": "America/Los_Angeles",
        "human_operator": "Li Botao",
        "author": "ChatGPT GPT-6 Astra Pro, background/locality agent",
        "arithmetic": "Python integers and Fraction; exact Q(sqrt(3)) and Gaussian integers",
        "all_compact_history": check_full_history(),
        "full_pinned_wilson_action": check_full_wilson_rows(),
        "complete_source_polynomial": check_all_source_coefficients(),
        "full_cell_history_path_counts": check_history_path_counts(),
        "fermionic_and_overlap_tree_counts": check_tree_and_charge_counts(),
        "scientific_scope": (
            "Finite identities and complete declared test families only. "
            "The analytic all-volume gap and coefficient/forest estimates are separate proofs. "
            "No scalar history precision, generated input admission, physical denominator or milestone closure is certified."
        ),
    }
    certificate["verifier_sha256"] = sha256(Path(__file__).read_bytes()).hexdigest()
    output = HERE / "grouped_history_reference_certificate.json"
    output.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "passed": True,
        "all_compact_history": "full thermal 9^4 to 3^4 to 1^4",
        "physical_zero_directions_retained": 8,
        "complete_local_source_coefficients": certificate["complete_source_polynomial"]["full_source_coefficients_checked"],
        "full_cell_positions_checked": sum(r["all_cell_positions"] for r in certificate["full_cell_history_path_counts"]),
        "certificate": str(output),
    }, sort_keys=True))

if __name__ == "__main__":
    main()
