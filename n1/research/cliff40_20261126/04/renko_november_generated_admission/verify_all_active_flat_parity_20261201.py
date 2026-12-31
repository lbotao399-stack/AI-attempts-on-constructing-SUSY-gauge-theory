"""Exact flat bare Schur symbols at two physical AP momenta, L=3 and m=0.

The formulas are #137 admitted_curved_history.md (1),(2),(5),(8),(9).
A prime p and a primitive 6*n-th root in F_p define an evaluation of
Z[zeta_(6*n)] via the cyclotomic polynomial. Every division below is
checked in this field. An inequality of the reduced symbols therefore
proves inequality of the characteristic-zero cyclotomic symbols. The
treatment of each momentum includes every one of the 3^4 Bloch aliases,
four spin directions and three identical free adjoint colors.

For the independent low-momentum check, on a spatially constant fiber
D_W = 1-T in a gamma_0 eigenspace. The one-cell time shift T has T^L=z,
z=exp(+/- i*k0), and normalized constant block vector b satisfies
<b,T^j b>=1-j*(1-z)/L for 0<=j<L. Geometrically summing gives
<b,(1-T)^-1 b>=L/(1-z)-(L-1)/2. Thus the physical contact and dilation
give S^-1=1/(1-z)+(3-L)/(2L). At L=3 the low symbol equals D_W(k0)
exactly in both eigenspaces. A temporal seam translation is unitary.
"""
from itertools import product
from math import isqrt, prod

RATIO = 3
# Each listed period is even. The first two are small geometric controls.
# For n=1024 the fine period is 3072 and the AP fine root has order 6144.
CASES = ((12, 73, 5), (96, 577, 5), (1024, 12289, 2))


def clifford_inverse(coefficients, prime):
    """Invert a I + sum b_mu gamma_mu using the entire signed Clifford norm."""
    scalar, *vector = coefficients
    denominator = (scalar**2 - sum(entry**2 for entry in vector)) % prime
    multiplier = pow(denominator, -1, prime)
    return tuple(component * multiplier % prime for component in (scalar, *(-v for v in vector)))


def wilson_symbol(phases, prime):
    half = pow(2, -1, prime)
    cosines = []
    signed_sines = []
    for phase in phases:
        reverse = pow(phase, -1, prime)
        cosines.append((phase + reverse) * half % prime)
        signed_sines.append((phase - reverse) * half % prime)  # i sin(q_mu)
    scalar = sum(1 - cosine for cosine in cosines) % prime
    return (scalar, *signed_sines)


def schur_symbol(momentum, n, prime, root):
    """momentum is measured in units pi/n on the coarse AP torus."""
    assert momentum[0] % 2 == 1 and all(k % 2 == 0 for k in momentum[1:])
    covariance = [1, 0, 0, 0, 0]  # contact before the final 1/L
    weight_total = 0
    active_aliases = 0
    seen = set()
    for shifts in product((-1, 0, 1), repeat=4):
        phases = tuple(pow(root, k + 2*n*ell, prime) for k, ell in zip(momentum, shifts))
        assert phases not in seen
        seen.add(phases)
        assert all(pow(phase, RATIO, prime) == pow(root, RATIO*k, prime)
                   for k, phase in zip(momentum, phases))
        # Centered 1D block sum, then tensor product and transpose weight.
        filter_value = prod((pow(q, -1, prime) + 1 + q) * pow(RATIO, -1, prime)
                            for q in phases) % prime
        weight = filter_value**2 % prime
        weight_total += weight
        active_aliases += weight != 0
        fine_inverse = clifford_inverse(wilson_symbol(phases, prime), prime)
        for index, component in enumerate(fine_inverse):
            covariance[index] += weight * component

    assert len(seen) == RATIO**4 and weight_total % prime == 1
    coarse_inverse = tuple(entry * pow(RATIO, -1, prime) % prime for entry in covariance)
    return clifford_inverse(coarse_inverse, prime), active_aliases


def check_period(n, prime, root):
    assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
    order = 2 * n * RATIO
    prime_divisors = {a for a in range(2, order + 1) if order % a == 0
                      and all(a % d for d in range(2, isqrt(a) + 1))}
    assert (prime - 1) % order == 0 and pow(root, order, prime) == 1
    assert all(pow(root, order // q, prime) != 1 for q in prime_divisors)
    low = (1, 0, 0, 0)
    shifted = (1 - n, n, n, n)  # equals low + pi*(1,1,1,1) modulo 2*pi
    low_symbol, low_active = schur_symbol(low, n, prime, root)
    high_symbol, high_active = schur_symbol(shifted, n, prime, root)
    assert low_active == 3 and high_active == 81
    assert low_symbol == wilson_symbol((pow(root, RATIO, prime), 1, 1, 1), prime)
    assert high_symbol[2:] == (0, 0, 0)  # paired spatial aliases at pi
    assert low_symbol != high_symbol
    print(f"n={n} p={prime} root={root} low={low_symbol} shifted={high_symbol}")


if __name__ == "__main__":
    for case in CASES:
        check_period(*case)
    print("PASS: full flat Schur symbols differ at each AP checkerboard momentum pair.")
