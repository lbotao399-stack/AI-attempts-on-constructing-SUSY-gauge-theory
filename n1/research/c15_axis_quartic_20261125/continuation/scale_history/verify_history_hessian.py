#!/usr/bin/env python3
"""Exact complete-block and scale identities for full_history_hessian.md.

The symbolic Fourier field is a test vector in the entire forest-coordinate
Hessian, not a replacement of that operator. The program retains every
81-path mean and every one of the 324 fine links before evaluating that
test vector. It checks no nonlinear minimum or uniform analytic theorem.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json

import sympy as s

z, a, c, d = s.symbols("z a c d")
sites = tuple(product(range(3), repeat=4))


def field(position, direction):
    if direction == 0:
        return c*z**position[0]
    if direction == 1:
        return a*z**position[0]
    return s.Integer(0)


def path_word(offset, direction):
    forward = [(mu, 1) for mu in range(4) for _ in range(offset[mu])]
    backward = [(mu, -1) for mu in reversed(range(4)) for _ in range(offset[mu])]
    return forward+[(direction, 1)]*3+backward


def path_sum(word):
    position = [0]*4
    answer = s.Integer(0)
    for direction, sign in word:
        if sign < 0:
            position[direction] -= 1
        answer += sign*field(position, direction)
        if sign > 0:
            position[direction] += 1
    return s.expand(answer), tuple(position)


means = []
all_paths = []
path_count = 0
word_occurrences = 0
for direction in range(4):
    total = s.Integer(0)
    direction_paths = []
    for offset in sites:
        word = path_word(offset, direction)
        value, endpoint = path_sum(word)
        assert endpoint == tuple(3 if mu == direction else 0 for mu in range(4))
        total += value
        direction_paths.append(value)
        path_count += 1
        word_occurrences += len(word)
    means.append(s.expand(total/81))
    all_paths.append(direction_paths)

P = 1+z+z**2
expected = [c*P+a*(1-z**3)*P/3, a*P, 0, 0]
assert all(s.expand(x-y) == 0 for x,y in zip(means,expected))


def forest_frame(position):
    root = tuple(3*(x//3) for x in position)
    offset = tuple(x-r for x,r in zip(position,root))
    return z**root[0]*(c*sum(z**r for r in range(offset[0]))
                      +offset[1]*a*z**offset[0])


forest_edges = set()
for offset in sites:
    position = [0]*4
    for direction in range(4):
        for _ in range(offset[direction]):
            forest_edges.add((tuple(position),direction))
            position[direction] += 1
assert len(forest_edges) == 80

relative = {}
for site in sites:
    for direction in range(4):
        endpoint = tuple(x+(mu == direction) for mu,x in enumerate(site))
        fixed = field(site,direction)+forest_frame(site)-forest_frame(endpoint)
        inherited = means[direction] if site[direction] == 2 else 0
        value = s.expand(fixed-inherited)
        relative[(site,direction)] = value
        assert s.diff(value,c) == 0
        if (site,direction) in forest_edges:
            assert value == 0

# This complex amplitude encodes two real Pauli colors, cosine and sine.
# Its squared absolute value is their full real square sum.
square = s.Integer(0)
for value in relative.values():
    value = value.subs(a,1)
    square += value*value.subs(z,1/z)
square = s.expand(square)
polynomial = (d**4-12*d**3+48*d**2-81*d+126)/27
fine_laplacian = 2-z-1/z
assert s.expand(square-81*fine_laplacian*
                polynomial.subs(d,fine_laplacian)) == 0

# Evaluate every plaquette word linearly, including the zero planes.
fine_curvature_square = s.Integer(0)
plaquette_count = 0
for site in sites:
    for first in range(4):
        for second in range(first+1,4):
            first_end = tuple(x+(mu == first) for mu,x in enumerate(site))
            second_end = tuple(x+(mu == second) for mu,x in enumerate(site))
            curl = s.expand(field(site,first)+field(first_end,second)
                            -field(second_end,first)-field(site,second))
            curl = curl.subs({a:1,c:0})
            fine_curvature_square += curl*curl.subs(z,1/z)
            plaquette_count += 1
assert plaquette_count == 486
assert s.expand(fine_curvature_square-81*fine_laplacian) == 0
# The actual positive finite-width correction uses the complete path variance.
path_variance = s.Integer(0)
for direction in range(4):
    for value in all_paths[direction]:
        deviation = s.expand(value-means[direction])
        assert s.diff(deviation,c) == 0
        deviation = deviation.subs(a,1)
        path_variance += deviation*deviation.subs(z,1/z)/81
variance_polynomial = (108+9*d-39*d**2+12*d**3-d**4)/729
assert s.expand(path_variance-81*fine_laplacian*
                variance_polynomial.subs(d,fine_laplacian)) == 0
assert s.expand(729*variance_polynomial-27-
                (3-d)*(9+(3-d)*(15-(d-3)**2))) == 0
u = s.symbols('u')
assert s.expand(s.Rational(5,3)*u-u**2/9-
                (s.Rational(25,4)-(u-s.Rational(15,2))**2/9)) == 0
assert variance_polynomial.subs(d,0) == s.Rational(4,27)
assert variance_polynomial.subs(d,3) == s.Rational(1,27)
assert s.Rational(1,27)/s.Rational(14,3) == s.Rational(1,126)
assert s.Rational(49,324)/s.Rational(8,3) == s.Rational(49,864)
assert s.Rational(4,27)/s.Rational(14,3) == s.Rational(2,63)
assert s.Rational(1,27)/s.Rational(8,3) == s.Rational(1,72)
assert s.factor(s.diff(27*polynomial,d)-
                (4*(d-2)**2*(d-5)-1)) == 0
assert polynomial.subs(d,0) == s.Rational(14,3)
assert polynomial.subs(d,3) == s.Rational(8,3)

# Every intermediate field is the actual complete linear mean of its input.
# Cyclotomic reduction verifies both final direction amplitudes are zero.
scale_checks = []
for depth in range(1,7):
    L = 3**depth
    transverse = s.Rational(1,L)
    longitudinal = s.Integer(0)
    for level in range(depth):
        zi = z**(3**level)
        Pi = 1+zi+zi**2
        longitudinal = s.expand(longitudinal*Pi
                                +transverse*(1-zi**3)*Pi/3)
        transverse = s.expand(transverse*Pi)
        length = 3**(level+1)
        exact_transverse = sum(z**r for r in range(length))/L
        exact_longitudinal = exact_transverse/3*sum(
            1-z**(3**r) for r in range(1,level+2))
        assert s.expand(transverse-exact_transverse) == 0
        assert s.expand(longitudinal-exact_longitudinal) == 0
    cyclotomic = s.Poly(s.cyclotomic_poly(L,z),z,domain=s.QQ)
    assert s.rem(s.Poly(transverse,z,domain=s.QQ),cyclotomic).is_zero
    assert s.rem(s.Poly(longitudinal,z,domain=s.QQ),cyclotomic).is_zero
    exact_sum = sum(28-Fraction(27,9**i) for i in range(depth))
    formula = 28*depth-Fraction(243,8)*(1-Fraction(1,9**depth))
    assert exact_sum == formula
    scale_checks.append({
        "depth":depth,
        "fine_period_in_each_direction":L,
        "terminal_period_in_each_direction":1,
        "all_level_complete_mean_residuals":"zero",
        "terminal_amplitudes_after_exact_cyclotomic_reduction":["0","0","0","0"],
        "full_inverse_euclidean_bound":str(3408*exact_sum),
    })

assert 3408*28 == 95424
assert Fraction(95424,8) == 11928
assert Fraction(3,8)*Fraction(16,729) == Fraction(2,243)
# The last inequality combines sin(pi/n)/(pi/n)>=3sqrt(3)/(2pi),
# proved in the note. No floating-point trigonometry is used here.
data = Path(__file__).read_bytes()
report = {
    "status":"PASS",
    "scope":"Exact complete-block algebra and finite multilevel cyclotomic identities; not an analytic closure theorem.",
    "arithmetic":"SymPy over rational polynomial and Laurent polynomial rings; fractions.Fraction.",
    "ordered_paths":path_count,
    "ordered_edge_occurrences":word_occurrences,
    "fine_links_retained":len(relative),
    "forest_edges":len(forest_edges),
    "independent_nonforest_edges":len(relative)-len(forest_edges),
    "fine_plaquettes":plaquette_count,
    "operator_definition":"The written theorem concerns the full three-color independent-coordinate Hessian. The finite program does not assemble that matrix.",
    "executed_test_vector":"Exactly two nonzero real Pauli colors, represented by one complex Fourier amplitude. The remaining coordinates have zero values in this vector; no operator sector is substituted for the full Hessian.",
    "complete_means":[str(x) for x in means],
    "relative_coordinate_square_over_curvature_square":str(polynomial),
    "polynomial_at_zero":"14/3",
    "polynomial_at_three":"8/3",
    "polynomial_derivative_times_27":"4*(d-2)**2*(d-5)-1",
    "depth_independent_level_l1_to_level_linf_inverse_bound":95424,
    "geometrically_summable_forcing_factor":11928,
    "depth_one_rayleigh_quotient":"3/8",
    "all_depth_rayleigh_upper_bound":"2*pi**4/(243*depth)",
    "scaled_rayleigh_limit":"3/14",
    "complete_path_variance_over_curvature_square":str(variance_polynomial),
    "variance_ratio_bounds":["1/27","49/324"],
    "finite_width_rayleigh_increment_bounds":["kappa/126","49*kappa/864"],
    "finite_width_depth_one_rayleigh":"3/8+kappa/72",
    "finite_width_rayleigh_limit":"2*kappa/63",
    "scale_checks":scale_checks,
    "script_git_blob":hashlib.sha1(
        b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
}
target=Path(__file__).with_name("history_hessian_certificate.json")
target.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({
    "status":report["status"],"paths":path_count,"plaquettes":plaquette_count,
    "fine_links":len(relative),"forest_edges":len(forest_edges),
    "nonforest_edges":len(relative)-len(forest_edges),
    "scale_depths_checked":len(scale_checks),
    "certificate":str(target),
},indent=2))

