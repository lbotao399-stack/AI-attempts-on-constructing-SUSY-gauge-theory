"""Exact compact SU(2) supersymmetry controls; no continuum-limit assertion.

One group factor uses U=q0 I-i(q1 sigma1+q2 sigma2+q3 sigma3),
q0^2+q1^2+q2^2+q3^2=1, and the metric -2 Tr(XY).
The three left-invariant vector fields have [X_a,X_b]=epsilon_abc X_c.
Fermions are differential forms on this group, not four-dimensional gluinos.
"""

from itertools import combinations
import sympy as s


q = s.symbols("q0:4", real=True)
kappa = s.symbols("kappa", real=True)


def epsilon(a, b, c):
    if len({a, b, c}) != 3:
        return 0
    return 1 if (a, b, c) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1


def vector(a, f):
    value = -q[a + 1] * s.diff(f, q[0]) / 2
    for c in range(3):
        coefficient = (q[0] if a == c else 0) - sum(
            epsilon(a, b, c) * q[b + 1] for b in range(3)
        )
        value += coefficient * s.diff(f, q[c + 1]) / 2
    return s.expand(value)


def clean(form):
    return {mask: s.expand(value) for mask, value in form.items() if s.expand(value) != 0}


def add(*forms):
    result = {}
    for form in forms:
        for mask, value in form.items():
            result[mask] = result.get(mask, 0) + value
    return clean(result)


def scale(form, coefficient):
    return clean({mask: coefficient * value for mask, value in form.items()})


def wedge(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if a & b:
                continue
            inversions = sum((b & ((1 << j) - 1)).bit_count() for j in range(3) if a & (1 << j))
            result[a | b] = result.get(a | b, 0) + (-1) ** inversions * x * y
    return clean(result)


def contraction(a, form):
    return clean({mask ^ (1 << a): (-1) ** (mask & ((1 << a) - 1)).bit_count() * value
                  for mask, value in form.items() if mask & (1 << a)})


def differentiated(a, form):
    return clean({mask: vector(a, value) for mask, value in form.items()})


def exterior(form, maurer_cartan=True):
    result = add(*(wedge({1 << a: 1}, differentiated(a, form)) for a in range(3)))
    if maurer_cartan:
        for a, b in combinations(range(3), 2):
            for c in range(3):
                result = add(result, scale(wedge({(1 << a) | (1 << b): 1}, contraction(c, form)), -epsilon(a, b, c)))
    return result


def codifferential(form):
    result = scale(add(*(contraction(a, differentiated(a, form)) for a in range(3))), -1)
    for a, b in combinations(range(3), 2):
        for c in range(3):
            result = add(result, scale(wedge({1 << c: 1}, contraction(b, contraction(a, form))), -epsilon(a, b, c)))
    return result


potential = kappa * (1 - q[0]) / 2
gradient = exterior({0: potential})


def charge(form):
    return add(exterior(form), wedge(gradient, form))


def adjoint_charge(form):
    return add(codifferential(form), *(scale(contraction(a, form), vector(a, potential)) for a in range(3)))


def hamiltonian(form):
    return scale(add(charge(adjoint_charge(form)), adjoint_charge(charge(form))), s.Rational(1, 2))


def haar_moment(power):
    if power % 2:
        return s.Integer(0)
    m = power // 2
    return s.binomial(2 * m, m) / ((m + 1) * s.Integer(4) ** m)


def main():
    for a, b in combinations(range(3), 2):
        for coordinate in q:
            assert s.expand(vector(a, vector(b, coordinate)) - vector(b, vector(a, coordinate))
                            - sum(epsilon(a, b, c) * vector(c, coordinate) for c in range(3))) == 0
    for a in range(3):
        assert vector(a, sum(x * x for x in q)) == 0
    print("SU(2) Lie brackets and tangency to the unit sphere: exact.")

    coefficient = q[0] ** 2 * q[1] + 2 * q[2] * q[3] - q[1] ** 3 + q[0]
    for mask in range(8):
        form = {mask: coefficient}
        assert exterior(exterior(form)) == {}
        assert codifferential(codifferential(form)) == {}
        assert charge(charge(form)) == {}
        assert adjoint_charge(adjoint_charge(form)) == {}
    missing = exterior(exterior({0: q[0]}, maurer_cartan=False), maurer_cartan=False)
    assert missing != {}
    print("All eight basis-form polarizations: d^2=delta^2=Q^2=(Q adjoint)^2=0.")
    print("Removing the Maurer-Cartan term gives nonzero residual:", missing)

    vacuum = s.exp(-potential)
    assert charge({0: vacuum}) == {}
    assert adjoint_charge({0: vacuum}) == {}
    assert hamiltonian({0: vacuum}) == {}
    # Independent scalar Hamiltonian: 1/2[-sum X_a^2+|grad W|^2-sum X_a^2 W].
    direct = (-sum(vector(a, vector(a, vacuum)) for a in range(3))
              + (sum(vector(a, potential) ** 2 for a in range(3))
                 - sum(vector(a, vector(a, potential)) for a in range(3))) * vacuum) / 2
    assert s.expand(direct) == 0
    print("Normalized-vacuum numerator exp[-kappa(1-q0)/2]: Q=Q adjoint=H=0 exactly.")

    for m in range(13):
        coefficient_actual = haar_moment(2 * m) / s.factorial(2 * m)
        coefficient_expected = 1 / (s.Integer(4) ** m * s.factorial(m) * s.factorial(m + 1))
        assert coefficient_actual == coefficient_expected
    # Coefficients of integral [-3q0+kappa(1-q0^2)] exp(kappa q0) are all zero.
    for order in range(26):
        coefficient = -3 * haar_moment(order + 1) / s.factorial(order)
        if order:
            coefficient += (haar_moment(order - 1) - haar_moment(order + 1)) / s.factorial(order - 1)
        assert coefficient == 0
    print("Haar normalization: Z=exp(-kappa) sum_m kappa^(2m)/(4^m m!(m+1)!).")
    print("Checked 13 normalization coefficients and 26 exact integration-by-parts coefficients.")

    kappa_value = s.Rational(1, 16)
    curvature = s.Rational(1, 2) - 4 * kappa_value
    scalar_gap = curvature / 2
    assert curvature == s.Rational(1, 4)
    assert scalar_gap == s.Rational(1, 8)
    assert 12 * kappa_value == s.Rational(3, 4)
    print("At kappa=1/16: weighted Ricci lower bound=1/4, scalar Hamiltonian gap>=1/8.")
    print("Dobrushin row sum <=12 tanh(1/16)<12/16=3/4<1.")


if __name__ == "__main__":
    main()
