"""Exact finite checks of the separated Ward traces in the neutral Cartan subspace."""

import sympy as sp


def require(value, label):
    if not value:
        raise ValueError(label)


def forward_shift(period):
    shift = sp.zeros(period)
    for site in range(period - 1):
        shift[site, site + 1] = 1
    shift[period - 1, 0] = -1
    return shift


def donor_spin():
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.kronecker_product(pauli[1], matrix) for matrix in pauli]
    gamma.append(sp.kronecker_product(pauli[0], sp.eye(2)))
    chir = sp.diag(1, 1, -1, -1)
    spin_j = sp.diag(sp.I * pauli[1], sp.I * pauli[1])
    charge = spin_j.inv() * chir
    require(spin_j.det() == 1, "Berezin orientation")
    for matrix in gamma:
        require(matrix * spin_j == spin_j * matrix.conjugate(), "spin reality")
    for pairing in (charge, charge * gamma[3]):
        require(spin_j.T * pairing.conjugate() * spin_j == pairing, "trace reality")
    return gamma, chir, charge


def covariance(period, mass, gamma_time, charge):
    shift = forward_shift(period)
    ident = sp.eye(4 * period)
    overlap = ((2 * ident - sp.kronecker_product(shift + shift.T, sp.eye(4))
                + sp.kronecker_product(shift - shift.T, gamma_time)) / 4)
    massive = mass * ident + (1 - mass) * overlap
    return -massive.inv() * sp.kronecker_product(sp.eye(period), charge.inv())


def translated_traces(period, frequency, mass, gamma, charge):
    covariance_matrix = covariance(period, mass, gamma[3], charge)
    angle = 2 * sp.pi * frequency / period
    clover = [2 * sp.cos(angle / 2) * sp.sin(site * angle) for site in range(period)]
    electric = gamma[3] * gamma[0]
    result = sp.zeros(3, 2)
    for source in range(period):
        for row, sink_spin in enumerate([electric, electric * gamma[3], gamma[0]]):
            offsets = [(0, 1)] if row == 0 else [(-1, -sp.S.Half), (1, sp.S.Half)]
            for offset, coefficient in offsets:
                wraps, sink = divmod(source + period // 3 + offset, period)
                block = covariance_matrix[4*sink:4*sink+4, 4*source:4*source+4]
                ordered = sink_spin * block * electric.T
                weight = coefficient * (-1)**wraps * clover[source] * clover[sink] / period
                for col, pairing in enumerate([charge, charge * gamma[3]]):
                    result[row, col] += weight * (pairing * ordered).trace()
    return result.applyfunc(sp.simplify)


def check_mass_reflection(gamma, chir, charge):
    period = 6
    mass = sp.Rational(1, 3)
    for frequency, targets in [(1, (-3, -sp.Rational(9, 2))),
                               (2, (-1, sp.Rational(3, 2)))]:
        at_zero = translated_traces(period, frequency, 0, gamma, charge)
        require((at_zero[0, 1], at_zero[2, 0]) == targets, "zero mass readings")
        require(at_zero[0, 0] == at_zero[1, 1] == at_zero[2, 1] == 0, "axial zeros")
        require(at_zero.row(1) == -at_zero.row(2), "electric supercurrent")
        even_odd = sp.Matrix([[-1, 1], [1, -1], [1, -1]])
        plus = translated_traces(period, frequency, mass, gamma, charge) / (1-mass)
        minus = translated_traces(period, frequency, -mass, gamma, charge) / (1+mass)
        require(minus == plus.multiply_elementwise(even_odd), "six reflection signs")
        require(translated_traces(period, frequency, 1, gamma, charge).is_zero_matrix,
                "ultralocal endpoint")
    require(chir * gamma[3] == -gamma[3] * chir, "time spin parity")


def check_ap_inverse():
    for period in (6, 12, 18, 24, 30, 36, 48):
        shift = forward_shift(period)
        # (r+1)/(r-1), acting on the space with r^N=-1.
        minus_i_cot = (shift + sp.eye(period)) * (shift - sp.eye(period)).inv()
        for separation in range(1, period):
            require(minus_i_cot[separation, 0] == 1, "positive time kernel")
            require(minus_i_cot[0, separation] == -1, "negative time kernel")


if __name__ == "__main__":
    donor_gamma, donor_chir, donor_charge = donor_spin()
    check_ap_inverse()
    check_mass_reflection(donor_gamma, donor_chir, donor_charge)
    print("PASS: donor trace reality, seven antiperiodic kernels, two exact Cartan signs,"
          " six mass parities, electric supercurrent and the mass-one endpoint.")

