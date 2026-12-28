"""Exact finite coefficient controls for the P09 local contact sub-invoice.

No lattice Haar quadrature, no acceptance of full Intake, no scale theorem.
The non-flat 3x3 examples test the proved contraction-matrix algebra only.
"""
from fractions import Fraction as F
from itertools import combinations
import json


def plus(a, b):
    out = dict(a)
    for i, v in b.items():
        out[i] = out.get(i, F(0)) + v
    return {i: v for i, v in out.items() if v}


def scale(a, c):
    return {i: c*v for i, v in a.items() if c*v}


def wedge(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            crossings = sum((j & ((1 << k)-1)).bit_count()
                            for k in range(i.bit_length()) if i & (1 << k))
            out[i | j] = out.get(i | j, F(0)) + (-1)**crossings*x*y
    return {i: v for i, v in out.items() if v}


def exp_even(q, max_power=6):
    out = term = {0: F(1)}
    for k in range(1, max_power+1):
        term = scale(wedge(term, q), F(1, k))
        out = plus(out, term)
    assert not wedge(term, q)
    return out


def weight(mask, radii):
    out = F(1)
    for i in range(mask.bit_length()):
        if mask & (1 << i):
            out *= radii[i]
    return out


def norm(poly, radii):
    return sum((abs(v)*weight(i, radii) for i, v in poly.items()), F(0))


def determinant(a):
    n = len(a)
    if not n:
        return F(1)
    return sum(((-1)**j*a[0][j]*determinant(
        [row[:j]+row[j+1:] for row in a[1:]]) for j in range(n)), F(0))


def minor(a, rows, cols):
    return determinant([[a[i][j] for j in cols] for i in rows])


def contact(d):
    q = {}
    for a in range(3):
        for b in range(3):
            q = plus(q, wedge({1 << (4*a): d[a][b]}, {1 << (4*b+3): F(1)}))
            q = plus(q, wedge({1 << (4*a+1): -d[a][b]}, {1 << (4*b+2): F(1)}))
    return exp_even(q)


def minor_sum(d, u, v):
    total = F(0)
    for k in range(4):
        for a in combinations(range(3), k):
            for b in combinations(range(3), k):
                w = F(1)
                for i in a:
                    w *= u[i]
                for j in b:
                    w *= v[j]
                total += abs(minor(d, a, b))*w
    return total


def exact_price(d, radii):
    return minor_sum(d, radii[0:12:4], radii[3:12:4])*minor_sum(
        d, radii[1:12:4], radii[2:12:4])


def derivative(poly, j):
    return {mask ^ (1 << j): (-1)**((mask & ((1 << j)-1)).bit_count())*v
            for mask, v in poly.items() if mask & (1 << j)}


def contract(poly, contact_poly):
    out = {}
    for mask, c in contact_poly.items():
        term = poly
        # Product d_i d_j acts by d_j first, as does the Fourier conjugate.
        for j in reversed(range(mask.bit_length())):
            if mask & (1 << j):
                term = derivative(term, j)
        out = plus(out, scale(term, c))
    return out


def fourier_sign(mask, n):
    complement = ((1 << n)-1) ^ mask
    count = complement.bit_count()
    crossings = sum((mask & ((1 << j)-1)).bit_count()
                    for j in range(n) if complement & (1 << j))
    return (-1)**(count*(count-1)//2+crossings)


def fourier(poly, n, inverse=False):
    full = (1 << n)-1
    out = {}
    for mask, c in poly.items():
        field = mask & full
        complement = full ^ field
        input_mask = complement if inverse else field
        out[(mask ^ field) | complement] = fourier_sign(input_mask, n)*c
    return out


I3 = [[F(i == j) for j in range(3)] for i in range(3)]
zero3 = [[F(0) for j in range(3)] for i in range(3)]
gamma_a = [[F(1, 2), F(1, 2), F(0)],
           [F(1, 2), F(1, 2), F(0)], [F(0), F(0), F(0)]]
gamma_b = [[F(1, 2), F(0), F(1, 2)],
           [F(0), F(0), F(0)], [F(1, 2), F(0), F(1, 2)]]
gamma_c = [[F(1, 2) if i == j else F(1, 4) for j in range(3)]
           for i in range(3)]
gammas = [I3, zero3, gamma_a, gamma_b, gamma_c]
weights = [[F(1)]*12, [F((i % 5)+1, 3) for i in range(12)],
           [F(2)]*12, [F(1, 2)]*12]
minor_checks = 0
operator_checks = 0
contacts = []

for gamma in gammas:
    # This finite check is matrix algebra; it does not realize a gauge field.
    for subset_size in range(1, 4):
        for subset in combinations(range(3), subset_size):
            assert minor(gamma, subset, subset) >= 0
            comp = [[I3[i][j]-gamma[i][j] for j in range(3)] for i in range(3)]
            assert minor(comp, subset, subset) >= 0
    d = [[(2*I3[i][j]+gamma[i][j])/9 for j in range(3)] for i in range(3)]
    kappa = contact(d)
    contacts.append(kappa)
    for radii in weights:
        tau = norm(kappa, radii)
        assert tau == exact_price(d, radii)
        minor_checks += 1
        h = [1/r for r in radii]
        saturated = {(1 << 12)-1: F(1)}
        contracted = contract(saturated, kappa)
        assert norm(contracted, h)/norm(saturated, h) == tau
        operator_checks += 1
        if len(set(radii)) == 1:
            rho = radii[0]
            x = rho*rho/3
            assert (1+F(2, 9)*rho*rho)**6 <= tau
            assert tau <= (1+9*x+9*x*x+x*x*x)**2
            col_upper = F(1)
            for j in range(3):
                col_upper *= 1+rho*rho*sum(abs(d[i][j]) for i in range(3))
            assert tau <= col_upper**2

flat_tau = norm(contacts[0], [F(1)]*12)
assert flat_tau == F(4, 3)**6 == F(4096, 729)
assert norm(plus(contacts[0], {0: F(-1)}), [F(1)]*12) == flat_tau-1

# Direct complete Fourier-conjugacy check on all 16 field basis monomials.
k4 = exp_even({(1 << 0) | (1 << 3): F(1, 3),
               (1 << 1) | (1 << 2): F(-1, 3)}, max_power=2)
for mask in range(16):
    poly = {mask: F(1)}
    assert fourier(fourier(poly, 4), 4, inverse=True) == poly
    assert contract(poly, k4) == fourier(wedge(k4, fourier(poly, 4)), 4, inverse=True)

# Twelve-field weighted complement identity and full-source contraction.
poly = {mask: F((-1)**i*(i+1), i+2) for i, mask in enumerate(
    [0, 1, 3, 15, 31, 63, 255, 511, 1023, 2047, 4095])}
rho = weights[1]
prefactor = weight(4095, rho)
assert norm(fourier(poly, 12), rho) == prefactor*norm(poly, [1/r for r in rho])
assert contract(poly, contacts[4]) == fourier(
    wedge(contacts[4], fourier(poly, 12)), 12, inverse=True)

# Negative control: two even marked factors have a genuine cross contact.
f = {(1 << 0) | (1 << 12): F(1)}
g = {(1 << 3) | (1 << 13): F(1)}
small_contact = {0: F(1), (1 << 0) | (1 << 3): F(1, 3)}
joint = contract(wedge(f, g), small_contact)
separate = wedge(contract(f, small_contact), contract(g, small_contact))
cross_contact = plus(joint, scale(separate, F(-1)))
assert cross_contact == {(1 << 12) | (1 << 13): F(1, 3)}

# Negative control: coefficientwise supremum cannot be replaced by sup(norm).
pointwise = max(norm(contacts[2], [F(1)]*12), norm(contacts[3], [F(1)]*12))
union = set(contacts[2]) | set(contacts[3])
sum_sups = sum(max(abs(contacts[2].get(i, 0)), abs(contacts[3].get(i, 0))) for i in union)
assert sum_sups > pointwise

# Exact squarefree jet combinatorics: all singleton/subset multiplicities kept.
q = 3
a = F(2, 5)
ell = 4
all_subset_sum = sum((2*ell*a)**mask.bit_count() for mask in range(1 << q))
assert all_subset_sum == (1+2*ell*a)**q
assert all_subset_sum != sum((2*ell*a)**j for j in range(q+1))

print(json.dumps({
    'status': 'PASS',
    'exact_minor_price_cases': minor_checks,
    'saturated_operator_norm_cases': operator_checks,
    'fourier_conjugacy_basis_cases': 16,
    'full_twelve_coordinate_fourier_and_contact': True,
    'flat_L3_uniform_unit_radius_price': str(flat_tau),
    'flat_contact_residual_price': str(flat_tau-1),
    'even_cross_factor_contact': str(cross_contact[(1 << 12) | (1 << 13)]),
    'pointwise_norm_example': str(pointwise),
    'coefficientwise_sup_norm_example': str(sum_sups),
    'negative_controls': ['drop full contact to scalar',
        'contract even factors separately', 'replace sum of suprema by supremum of norm',
        'omit squarefree jet subset multiplicities'],
    'scope': 'exact finite exterior and contraction-matrix algebra; no physical Haar integral or full Intake'
}, indent=2))
