"""Independent finite controls of time-reflection dissemination.

These exact finite matrices test the noncommuting trace inequality and
the ring combinatorics. They do not perform the physical gauge integral.
"""
from itertools import product
from fractions import Fraction
import json
import sympy as s

patterns = 0
reflections = 0
interface_checks = 0
fixtures = [
    (s.Matrix([[2, 1], [1, 2]]), s.Matrix([[1, 1+s.I], [1-s.I, -2]])),
    (s.Matrix([[3, 1-s.I], [1+s.I, 2]]), s.Matrix([[-1, 2], [2, 1]])),
]
for positive, marked in fixtures:
    assert positive.is_hermitian and marked.is_hermitian
    assert positive[0, 0] > 0 and positive.det() > 0
    assert marked.det() < 0  # positivity of the marked transfer is unnecessary
    assert positive*marked != marked*positive
    for extent in (4, 6, 8):
        half = extent//2
        homogeneous = [s.trace(positive**extent), s.trace(marked**extent)]
        assert homogeneous[0] > 0 and homogeneous[1] > 0
        for word in product((0, 1), repeat=extent):
            operators = [positive if letter == 0 else marked for letter in word]
            value = s.trace(s.prod(operators, start=s.eye(2)))
            square = s.expand(value*s.conjugate(value))
            rhs = homogeneous[0]**(2*word.count(0))*homogeneous[1]**(2*word.count(1))
            assert s.expand(square**extent-rhs) <= 0
            patterns += 1
            # The actual unnormalized reflection Cauchy--Schwarz step.
            left = s.prod(operators[:half], start=s.eye(2))
            right = s.prod(operators[half:], start=s.eye(2))
            left_cost = s.trace(left*left.conjugate().T)
            right_cost = s.trace(right.conjugate().T*right)
            assert s.expand(square-left_cost*right_cost) <= 0
            reflections += 1

for extent in (4, 6, 8, 10):
    half = extent//2
    for word in product((0, 1), repeat=extent):
        interfaces = sum(word[i] != word[(i+1)%extent] for i in range(extent))
        if not interfaces:
            continue
        # Rotate one actual interface to the boundary between last and first.
        cut = next(i for i in range(extent) if word[i-1] != word[i])
        rotated = word[cut:] + word[:cut]
        left = rotated[:half]
        right = rotated[half:]
        doubles = (left+left[::-1], right+right[::-1])
        counts = [sum(w[i] != w[(i+1)%extent] for i in range(extent)) for w in doubles]
        assert min(counts) < interfaces
        interface_checks += 1

# Full 12-generator one-spatial-site free Majorana fixture, AP temporal extent2.
# This is a finite algebra diagnostic, not the N>=36 interacting regulator.
for mass in (Fraction(-1, 2), Fraction(-1, 2592), Fraction(0), Fraction(1, 3)):
    spatial_pfaffian = (1+mass)**6
    full_pfaffian = ((1+mass)**2+1)**6
    assert spatial_pfaffian**2 <= full_pfaffian

print(json.dumps({
    "noncommuting_exact_pattern_bounds": patterns,
    "raw_reflection_cauchy_schwarz_bounds": reflections,
    "arbitrary_even_ring_interface_reductions": interface_checks,
    "full_twelve_generator_free_AP_fixtures": 4,
    "marked_transfer_may_be_indefinite": True,
    "physical_Haar_integral_performed": False,
    "continuum_or_uniform_RG_claim": False,
}, indent=2, sort_keys=True))
