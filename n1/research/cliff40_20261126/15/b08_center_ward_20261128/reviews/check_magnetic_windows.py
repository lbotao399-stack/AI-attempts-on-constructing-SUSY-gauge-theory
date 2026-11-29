"""Exact checks for the relative Gaussian comparison and the forest Casimir insertion."""
from fractions import Fraction
from pathlib import Path
import re
import runpy

import sympy as s


source = runpy.run_path(str(Path(__file__).with_name("check_ordered_magnetic_norm.py")))
h = source["h"]
B = source["wilson"]
pairing = s.zeros(B.rows)
for i in range(B.rows):
    for j in range(i + 1, B.rows):
        pairing[i, j] = (s.I + i - 2*j)/8
        pairing[j, i] = -pairing[i, j]
L = s.eye(B.rows).row_join(s.zeros(B.rows)).col_join(pairing.row_join(s.eye(B.rows)))
S = L.H * s.diag(B, B.inv().T) * L
upper = h.row_join(s.zeros(h.rows, h.cols))
difference = S.inv() - s.eye(S.rows)/17
expected = h * (B.inv() - 2*s.eye(B.rows)/17 + (B + pairing.H*B.inv().T*pairing)/17**2) * h.H
assert (upper*difference*S*difference*upper.H - expected).applyfunc(s.expand) == s.zeros(2)
assert 7 + Fraction(1, 2592) + 9/(1 - Fraction(1, 2592)) < 17

x, beta, z = s.symbols("x beta z")
p = s.Integer(1)
for k in range(1, 7):
    first = s.diff(p, x) + beta*p
    second = s.diff(first, x) + beta*first
    p = s.expand((3*x*first - (1-x*x)*second)/4)
    assert s.degree(p, beta) == 2*k
    assert s.expand(p.coeff(beta, 2*k) - (-s.Rational(1, 4))**k*(1 - x*x)**k) == 0
numerator = s.Poly(s.expand((1 + 2*z)**4 - 1), z)
upper_bound = s.Poly(s.expand(16*z*(1 + z)**3*(1 + 2*z)**2), z)
assert all(value >= 0 for value in (upper_bound-numerator).all_coeffs())

for name in ("magnetic_spectral_window", "forest_magnetic_propagation", "ordered_magnetic_norm", "electric_commutator_window"):
    path = Path(__file__).with_name(name + ".md")
    proof = path.read_text()
    for target in re.findall(r'\]\(([^()]*\.md|[^()]*\.py)\)', proof):
        assert (path.parent / target).is_file(), (name, target)
    assert proof.count("$$") % 2 == 0
    assert not any(ord(c) < 32 and c != "\n" for c in proof)
print("Exact relative Gaussian error, Casimir powers 1 through 6, four-link ratio polynomial, and proof links passed.")

# A separate rational, noncommuting test of each plaquette-link incidence in the local electric commutator.
pauli = source["pauli"]
links = []
for a, b, c, d in ((1, 2, 2, 4), (2, -1, 2, 4), (2, 4, -1, 2), (4, 2, 2, -1)):
    vector = sum((v*sigma for v, sigma in zip((b, c, d), pauli)), s.zeros(2))
    link = (a*s.eye(2) + s.I*vector)/5
    assert (link.H*link).applyfunc(s.expand) == s.eye(2)
    links.append(link)


def traced_leaf(factors):
    product = factors[0]*factors[1]*factors[2].H*factors[3].H
    return s.expand(s.trace(product)/2)


f = traced_leaf(links)
assert abs(f) < 1
for link_index in range(4):
    for left in (False, True):
        components = []
        for sigma in pauli:
            generator = -s.I*sigma/2
            changed = links.copy()
            u = links[link_index]
            changed[link_index] = generator*u if left else u*generator
            components.append(traced_leaf(changed))
        assert sum(component**2 for component in components) == (1-f**2)/4
print("All eight color-gradient incidences of a noncommuting rational plaquette passed.")
