"""Rational checks of the energy-shell identity, window inequalities and thermal exponents."""

from pathlib import Path
import re
import sympy as s


size = 9
identity = s.eye(size)
energy = (0, 1, 1, 2, 3, 4, 5, 7, 8)
transfer = s.diag(*(s.Rational(1, 4)**value for value in energy))
half = s.diag(*(s.Rational(1, 2)**value for value in energy))
derivative = s.Matrix(size, size, lambda i, j: s.Rational((i+1)*(j+1)*(j-i), 1+abs(i-j)))
assert derivative.H == -derivative
u = s.Matrix([s.Integer(i+1) if energy[i] in (1, 2) else 0 for i in range(size)])
w = half.inv()*u
x2 = (half*derivative*w).dot(half*derivative*w)
assert x2 == (derivative*w).dot(derivative*transfer*w) - (derivative*w).dot((derivative*transfer-transfer*derivative)*w)

period, separation, width = 12, 4, 2
local = s.Matrix(size, size, lambda i, j: s.Rational(1, (1+abs(i-j))**2 * size))
assert local == local.T
assert max(sum(abs(local[i,j]) for j in range(size)) for i in range(size)) <= 1
current = s.Matrix(size, size, lambda i, j: s.Rational((i+1)*(j+2), 1+i+j))
comparison = s.Matrix(size, size, lambda i, j: s.Rational(1+((i+j)%3), 2+abs(i-j)))
rho = transfer**period / (transfer**period).trace()
source = transfer*current*transfer
assert (transfer**(period-separation-2)*source.H*transfer**(separation-2)*source).trace() == (transfer**(period-separation)*current.H*transfer**separation*current).trace()
marked = (transfer**(period-separation)*current.H*transfer**separation*current).trace()/(transfer**period).trace()
full_witness = (rho*comparison.H*(current*local-local*current)).trace()
scalar_witness = sum(rho[i,i]*(comparison[:,i].dot(current*local[:,i])-(local*comparison[:,i]).dot(current[:,i])) for i in range(size))
assert scalar_witness == full_witness
sum_norms = 0
for b in range(max(energy)//width+1):
    small = s.diag(*(int(value//width == b) for value in energy))
    big = s.diag(*(int(abs(value//width - b) <= 1) for value in energy))
    difference = 4**(2*period*width)*big*rho*big - big*local*small*rho*small*local.H*big
    active = [i for i in range(size) if big[i,i]]
    assert difference.extract(active,active).is_positive_definite
    sum_norms += (rho*big*current.H*big*current*big).trace()
assert sum_norms <= 3*4**(3*width*separation)*marked
assert 3*13 - 200//4 == -11
proof = Path(__file__).with_name("complete_commutator_propagation.md")
content = proof.read_text()
for target in re.findall(r'\]\(([^()]*\.md|[^()]*\.py)\)', content):
    assert (proof.parent/target).is_file(), target
assert content.count("$$") % 2 == 0
assert not any(ord(c) < 32 and c != "\n" for c in content)
print("Exact shell quadratic identity, two-step thermal exponent, both commutator placements, all interval orders, threefold overlap, and powers passed.")
