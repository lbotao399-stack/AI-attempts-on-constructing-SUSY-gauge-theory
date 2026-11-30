"""Exact checks for the translated magnetic tests of the full physical current."""

from itertools import combinations, product
from pathlib import Path
import importlib.util

import sympy as s

fixture = (Path(__file__).resolve().parents[2] /
           "b08_complete_current_energy_20261128/integrated/verify_complete_current_short_time_bound.py")
spec = importlib.util.spec_from_file_location("short_time_source", fixture)
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)

pauli, chiral = source.gamma_frame()
eps = s.I * pauli[1]
identity, zero = s.eye(2), s.zeros(2)
unitary = s.I * s.BlockMatrix([[identity, identity], [-identity, identity]]).as_explicit() / s.sqrt(2)
canonical = [s.simplify(unitary * gamma * unitary.H) for gamma in chiral]
assert canonical == [s.diag(identity, -identity)] + chiral[1:]
charge = unitary.inv().T * (chiral[2] * chiral[0]) * unitary.inv()
assert charge == s.BlockMatrix([[zero, eps], [eps, zero]]).as_explicit()

for i in range(3):
    electric = canonical[0] * canonical[1+i]
    assert electric[2:, :2] * eps == s.I * pauli[i] * eps
    assert electric[:2, 2:] == -eps * (electric[2:, :2] * eps).conjugate()
    cov_upper = -s.I * canonical[1+i] * charge.inv()
    assert (-eps) * cov_upper[:2, :2] * eps == -eps * pauli[i]

# Both Wilson link incidences at a common vertex, using the original four leaves.
# Rational midpoint phases give rational (complex) spectra everywhere in the test.
phases = [s.Rational(3, 5) + s.I*s.Rational(4, 5),
          s.Rational(5, 13) - s.I*s.Rational(12, 13),
          s.Rational(7, 25) + s.I*s.Rational(24, 25)]
half_cosine = [s.re(v) for v in phases]
wave = [s.expand_complex(v**2).simplify() for v in phases]
hat = [2*s.im(v) for v in phases]
gen = [-s.I * sigma / 2 for sigma in pauli]
for i, j in product(range(3), repeat=2):
    link = gen[j]
    assert -2 * s.trace(gen[i] * (link - link.H)/8) == s.Rational(i == j, 4)

spin_count = 0
curl_count = 0
for k, l in combinations(range(3), 2):
    blade = pauli[k]*pauli[l]
    assert eps * blade.conjugate() == blade * eps
    for i in range(3):
        coeff = 0
        for leaf in source.clover_edges(k, l):
            for site, direction, sign in leaf:
                if direction == i:
                    site_phase = s.prod(v**power for v, power in zip(wave, site))
                    coeff += sign * site_phase * (1 + wave[i])/4
        expected = 2*s.I*half_cosine[k]*half_cosine[l] * (
            int(i == l)*half_cosine[l]*hat[k] - int(i == k)*half_cosine[k]*hat[l])
        assert s.simplify(coeff - expected) == 0
        curl_count += 1
        for j in range(3):
            trace = s.trace(s.I * pauli[i] * eps * (-eps*pauli[j]) * blade.H)
            assert trace == 2*s.I*(int(i == k and j == l)-int(i == l and j == k))
            spin_count += 1

# Exact differentiated creator pairing on a noncommuting smooth Fock frame.
creators = [source.car_annihilation(i, 2).H for i in range(2)]
ann = [c.H for c in creators]
t = s.symbols("t", real=True)
frame = ((s.eye(4) + (1+s.I)*t*ann[0]*ann[1])
         * s.diag(1, 1+t, 2+t, (1+t)*(2+t)))
at = s.Rational(1, 3)
cf = frame.subs(t, at)
dcf = frame.diff(t).subs(t, at)
tangent = cf.inv() * dcf
B = cf.H * creators[0] * cf.H.inv()
def bracket(a, b):
    return a*b-b*a
def jordan(a, b):
    return a*b+b*a
for first, second in [(t, t**2), (2-t, 1+3*t), (1+s.I*t, (1-s.I)*t)]:
    coeff = first*creators[0] + second*creators[1]
    X = cf.H * coeff.subs(t, at) * cf.H.inv()
    W = cf.H * coeff.diff(t).subs(t, at) * cf.H.inv()
    dB = bracket(tangent.H, B)
    dX = bracket(tangent.H, X) + W
    assert jordan(B, X).applyfunc(s.simplify) == s.zeros(4)
    exact = 2*B*dX + jordan(dB + tangent*B-B*tangent.H, X)
    expected = 2*B*W + bracket(X, tangent+tangent.H)*B
    assert (exact-expected).applyfunc(s.simplify) == s.zeros(4)

v = s.symbols("v", nonnegative=True)
mass = s.symbols("m", real=True)
b = 1+v+mass
sine_square = 2*v-v**2
delta_square = (b**2-1-sine_square)**2 + 4*b**2*sine_square
assert s.expand(delta_square-(b**2+1+sine_square)**2+4*b**2) == 0
ratio_square = s.factor((b**2*(2*v)*(2*v+4)/delta_square).subs(mass, 0))
assert s.simplify(ratio_square-(1+v)**2*(v+2)/(2+3*v)) == 0
assert ratio_square.subs(v, 0) == 1 and ratio_square.subs(v, 1) == s.Rational(12, 5)
for m in [s.Rational(-1, 2592), s.Rational(1, 2592)]:
    assert delta_square.subs({v: 0, mass: m}) > 0

transfer_count = 0
for n in [6, 9, 12, 21]:
    for separation in range(2, n-1):
        for r in [s.Rational(1,3), s.Rational(2,3), s.Integer(1), s.Rational(3,2), s.Integer(3)]:
            fwd = r**separation / (1+r**n)
            rev = r**(n-separation) / (1+r**n)
            assert 2*fwd >= s.Integer(3)**(-max(separation, n-separation))
            assert 2*(fwd+rev) >= s.Integer(3)**(-min(separation, n-separation))
            transfer_count += 1

print(f"{spin_count} exact projected spin traces, {curl_count} complete two-link four-leaf curls,"
      f" 3 differential Fock identities, and {transfer_count} transfer pairs passed.")
print("Both original spin frames, Wilson covariance, adjunction, and the ratios 1 and 12/5 passed.")

parity = s.I * canonical[0]
spin_conjugation = s.diag(eps, eps)
assert parity.det() == 1 and parity.T * charge * parity == charge
for i, gamma in enumerate(canonical):
    assert spin_conjugation * gamma.conjugate() * spin_conjugation.inv() == gamma
    assert parity * gamma * parity.H == (gamma if i == 0 else -gamma)
for left, right in combinations(range(4), 2):
    k, l = left+1, right+1
    original = {(k, l, -k, -l), (l, -k, -l, k),
                (-k, -l, k, l), (-l, k, l, -k)}
    reflected = {tuple(step if abs(step) == 1 else -step for step in word) for word in original}
    if left == 0:
        assert reflected == {tuple(-step for step in reversed(word)) for word in original}
    else:
        assert reflected == original
print("All 6 clover plane parities and 4 Clifford and antiunitary transformation laws passed.")

temporal_embedding = eps.col_join(zero)
for matrices, embedding in [(canonical, temporal_embedding),
                            (chiral, unitary.H * temporal_embedding)]:
    magnetic = [matrices[k]*matrices[l]*embedding for k, l in combinations(range(1, 4), 2)]
    electric = [matrices[0]*matrices[i]*embedding for i in range(1, 4)]
    for blade, electric_blade in product(magnetic, electric):
        assert blade.H * electric_blade == s.zeros(2)
    for (i, left), (j, right) in product(enumerate(magnetic), repeat=2):
        assert s.trace(left.H*right) == 2*int(i == j)
print("18 filled-state magnetic-electric zero matrices and 18 magnetic overlaps passed in both frames.")
