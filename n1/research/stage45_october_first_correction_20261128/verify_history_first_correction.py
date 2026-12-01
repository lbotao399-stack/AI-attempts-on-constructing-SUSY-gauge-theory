"""Exact order-g^2 replay for a correlated gauge/fermion polynomial toy model."""

from fractions import Fraction as F
from functools import lru_cache

# Exact exterior arithmetic from the preceding singular-history replay.
ONE = {0: F(1)}


def mat_scale(a, s):
    return [[s*x for x in row] for row in a]


def mat_mul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def add(a,b):
    result = a.copy()
    for key, coeff in b.items():
        result[key] = result.get(key, 0)+coeff
        if not result[key]:
            del result[key]
    return result


def scale(a,s):
    return {i:s*x for i,x in a.items() if s*x}


def sum_polys(items):
    result = {}
    for x in items:
        result = add(result, x)
    return result


def multiply(a,b):
    result = {}
    for left,x in a.items():
        for right,y in b.items():
            if left & right:
                continue
            sign = (-1)**sum((right & ((1 << i)-1)).bit_count()
                             for i in range(left.bit_length()) if left >> i & 1)
            key = left | right
            result[key] = result.get(key, 0)+sign*x*y
    return {key: value for key,value in result.items() if value}


def exterior_exp(a):
    assert 0 not in a
    term = ONE
    acc = ONE
    for k in range(1, 8):
        term = scale(multiply(term, a), F(1,k))
        acc = add(acc, term)
    assert not multiply(term, a)
    return acc


def generator(i):
    return {1 << i: F(1)}


def paired(a, matrix, b):
    """a^T (matrix tensor C) b with ordered Grassmann multiplication."""
    return sum_polys(
        scale(add(multiply(a[2*i], b[2*j+1]),
                  scale(multiply(a[2*i+1], b[2*j]),-1)), matrix[i][j])
        for i in range(len(matrix)) for j in range(len(matrix[0]))
        if matrix[i][j]
    )


mul = multiply
K = ((F(2), F(1, 2)), (F(1, 2), F(1)))


def mixed_add(*args):
    out = {}
    for value in args:
        for powers, fermion in value.items():
            out[powers] = add(out.get(powers, {}), fermion)
    return out


def mixed_mul(a, b):
    out = {}
    for (i, j), left in a.items():
        for (k, l), right in b.items():
            indices = i + k, j + l
            out[indices] = add(out.get(indices, {}), mul(left, right))
    return out


def term(i, j, coefficient):
    return {(i, j): coefficient}


@lru_cache(None)
def moment(i, j):
    if (i, j) == (0, 0):
        return F(1)
    if (i + j) % 2:
        return F(0)
    if i == 0:
        return (j - 1) * K[1][1] * moment(i, j - 2)
    same = (i - 1) * K[0][0] * moment(i - 2, j) if i >= 2 else F(0)
    other = j * K[0][1] * moment(i - 1, j - 1) if j else F(0)
    return same + other


def integrate_gauge(poly):
    out = {}
    for (i, j), coeff in poly.items():
        out = add(out, scale(coeff, moment(i, j)))
    return out


def integrate_fermion(poly, reference):
    return {mask >> 4: coeff for mask, coeff in mul(poly, reference).items()
            if mask & 15 == 15}


def trace(matrix):
    return sum(matrix[i][i] for i in range(len(matrix)))


def main():
    psi = [generator(i) for i in range(4)]
    chi = [generator(i) for i in range(4, 8)]
    base = [[F(2), F(1, 2)], [F(1, 2), F(3)]]
    matrix = (
        [[F(1), F(1, 3)], [F(1, 3), F(-1, 2)]],
        [[F(2, 3), F(-1, 4)], [F(-1, 4), F(1)]],
    )
    matrix2 = (
        ([[F(2), F(1)], [F(1), F(0)]], [[F(0), F(1)], [F(1), F(1)]]),
        ([[F(0), F(1)], [F(1), F(1)]], [[F(1), F(1)], [F(1), F(-1)]]),
    )
    source = [[F(1, 3), F(0)], [F(1, 5), F(2, 3)]]
    sources = (
        [[F(2), F(0)], [F(1), F(2)]],
        [[F(1), F(1)], [F(0), F(-1)]],
    )
    base_exponent = add(scale(paired(psi, base, psi), F(-1, 2)),
                        paired(chi, source, psi))
    reference = exterior_exp(base_exponent)
    reference_result = integrate_fermion(ONE, reference)
    reference_scalar = reference_result[0]
    unit_correction = add(scale(reference_result, 1 / reference_scalar), scale(ONE, -1))
    inverse_reference = scale(
        add(add(ONE, scale(unit_correction, -1)), mul(unit_correction, unit_correction)),
        1 / reference_scalar,
    )
    assert mul(reference_result, inverse_reference) == ONE

    def expected(poly):
        return mul(inverse_reference, integrate_fermion(poly, reference))

    a = tuple(add(scale(paired(psi, matrix[i], psi), F(-1, 2)),
                  paired(chi, sources[i], psi)) for i in range(2))
    aa = tuple(tuple(scale(paired(psi, m, psi), F(-1, 2)) for m in row)
               for row in matrix2)
    ferm1 = mixed_add(term(1, 0, a[0]), term(0, 1, a[1]))
    ferm2 = mixed_add(term(2, 0, scale(aa[0][0], F(1, 2))),
                      term(1, 1, aa[0][1]), term(0, 2, scale(aa[1][1], F(1, 2))))
    j = (F(1, 2), F(-2, 3))
    cubic = mixed_add(term(3, 0, scale(ONE, F(1, 3))),
                      term(2, 1, scale(ONE, F(-1, 4))),
                      term(0, 3, scale(ONE, F(1, 2))))
    cubic_tensor = (((F(2), F(-1, 2)), (F(-1, 2), F(0))),
                    ((F(-1, 2), F(0)), (F(0), F(3))))
    haar1 = mixed_add(term(1, 0, scale(ONE, j[0])), term(0, 1, scale(ONE, j[1])))
    gauge1 = mixed_add(haar1, mixed_mul(term(0, 0, scale(ONE, -1)), cubic))
    # Arbitrary fixed second-order pure gauge term must cancel in the ratio.
    gauge2 = mixed_add(term(4, 0, scale(ONE, F(-7, 12))),
                       term(0, 2, scale(ONE, F(3, 10))),
                       mixed_mul(cubic, cubic))
    assert not integrate_gauge(mixed_add(gauge1, ferm1))
    full2 = mixed_add(gauge2, ferm2, mixed_mul(gauge1, ferm1),
                      mixed_mul(term(0, 0, scale(ONE, F(1, 2))), mixed_mul(ferm1, ferm1)))
    exact = add(expected(integrate_gauge(full2)), scale(integrate_gauge(gauge2), -1))

    mu = [sum(K[i][j_] * (j[j_] - sum(cubic_tensor[j_][p][q] * K[p][q]
                  for p in range(2) for q in range(2)) / 2) for j_ in range(2))
          for i in range(2)]
    assert mu == [integrate_gauge(mixed_mul(term(1, 0, ONE), gauge1))[0],
                  integrate_gauge(mixed_mul(term(0, 1, ONE), gauge1))[0]]
    predicted = {}
    for i in range(2):
        predicted = add(predicted, scale(expected(a[i]), mu[i]))
        for j_ in range(2):
            predicted = add(predicted, scale(expected(add(aa[i][j_], mul(a[i], a[j_]))),
                                             K[i][j_] / 2))
    assert exact == predicted

    determinant = base[0][0] * base[1][1] - base[0][1] ** 2
    inverse = mat_scale([[base[1][1], -base[0][1]], [-base[1][0], base[0][0]]], 1 / determinant)
    # All internal site blocks are tensored with the two-coordinate charge form.
    first = [mat_mul(inverse, m) for m in matrix]
    scalar = sum(mu[i] * trace(first[i]) for i in range(2))
    scalar += sum(K[i][j_] * (trace(mat_mul(inverse, matrix2[i][j_]))
                      + trace(first[i]) * trace(first[j_])
                      - trace(mat_mul(first[i], first[j_]))) / 2
                  for i in range(2) for j_ in range(2))
    assert exact[0] == scalar
    assert exact[15], "a nonzero complete quartic term is needed"
    print(f"All 16 external coefficients agree, scalar {exact[0]}, quartic {exact[15]}.")


if __name__ == "__main__":
    main()
