"""Exact two-copy Wick signs, kernel saturation, and physical noise contacts."""
from itertools import combinations, product

import sympy as sp


def pfaffian(matrix):
    if matrix.rows == 0:
        return sp.S.One
    value = sp.S.Zero
    for j in range(1, matrix.rows):
        if matrix[0, j]:
            indices = [i for i in range(1, matrix.rows) if i != j]
            value += (-1)**(j+1) * matrix[0, j] * pfaffian(matrix.extract(indices, indices))
    return value


def skew(entries):
    matrix = sp.zeros(4)
    for (i, j), value in zip(combinations(range(4), 2), entries, strict=True):
        matrix[i, j], matrix[j, i] = value, -value
    return matrix


def permutation_sign(indices):
    return (-1)**sum(a > b for i, a in enumerate(indices) for b in indices[i+1:])


def even_subsets(size):
    return [subset for k in range(0, size+1, 2) for subset in combinations(range(size), k)]


def normalized_replica(covariance, defect, terminal):
    # Expansion of exp(chi^T A chi / 2) on a subset has coefficient Pf(A_subset).
    subsets = even_subsets(4)
    result = sp.S.Zero
    for first in subsets:
        left = pfaffian(defect.extract(first, first))
        for second in subsets:
            indices = first + tuple(4+j for j in second)
            result += left * pfaffian(terminal.extract(second, second)) * pfaffian(
                covariance.extract(indices, indices)
            )
    return result.expand()


def replica_word(covariance, defect, rows):
    result = sp.S.Zero
    for first in even_subsets(4):
        indices = first + tuple(4+j for j in rows)
        result += pfaffian(defect.extract(first, first)) * pfaffian(covariance.extract(indices, indices))
    return result.expand() / 3**len(rows)  # b=9, physical mean b^(-1/2).


def raw_word(precision, rows):
    remaining = tuple(i for i in range(4) if i not in rows)
    return permutation_sign(rows + remaining) * pfaffian(precision.extract(remaining, remaining)) / 3**len(rows)


def with_contacts(noise, rows, physical_mean):
    total = sp.S.Zero
    for positions in even_subsets(len(rows)):
        others = tuple(i for i in range(len(rows)) if i not in positions)
        contracted = tuple(rows[i] for i in positions)
        uncontracted = tuple(rows[i] for i in others)
        total += (permutation_sign(positions + others)
                  * pfaffian(noise.extract(contracted, contracted))
                  * physical_mean(uncontracted))
    return total.expand()


def generate_word(covariance, defect, rows):
    # Each pair enters a rank-two quadratic factor, hence the result is multiaffine.
    total = sp.S.Zero
    for signs in product((-1, 1), repeat=len(rows)//2):
        terminal = sp.zeros(4)
        for j, sign in enumerate(signs):
            first, second = rows[2*j:2*j+2]
            terminal[first, second] += sp.Rational(sign, 9)
            terminal[second, first] -= sp.Rational(sign, 9)
        total += sp.prod(signs) * normalized_replica(covariance, defect, terminal)
    return (total / 2**(len(rows)//2)).expand()


def main():
    z = sp.Symbol('z')
    incoming = skew([2, 1, 0, -1, 2, 3])
    terminal = skew([1, 2, 1, 0, 3, 2])
    single_covariance = -incoming.inv()
    covariance = sp.BlockMatrix([[single_covariance, z*single_covariance],
                                 [z*single_covariance, single_covariance]]).as_explicit()
    spin_block = sp.Matrix([[0, 1], [-1, 0]])
    charge_matrix = sp.diag(spin_block, -spin_block)
    noise = -sp.Rational(4, 9) * charge_matrix.inv()  # (1-b^(-1))/2 = 4/9.
    permuted_rows = (2, 0, 3, 1)
    points = [-3, -2, -1, 0, 1, 2, 3, sp.Rational(1, 3), sp.Rational(1, 2)]
    for outgoing in (skew([1, 1, 2, 3, 1, 4]), skew([2, 0, 0, 0, 0, 0]), sp.zeros(4)):
        defect = outgoing - incoming
        radical = 4-outgoing.rank()
        polynomial = sp.Poly(normalized_replica(covariance, defect, terminal), z)
        assert polynomial.eval(0) == pfaffian(outgoing)*pfaffian(incoming+terminal)/pfaffian(incoming)**2
        assert polynomial.eval(1) == pfaffian(outgoing+terminal)/pfaffian(incoming)
        assert all(power % 2 == 0 and power >= radical for (power,) in polynomial.monoms())
        # Both squared expressions have degree at most eight in z.
        for value in points:
            squared = (sp.eye(8) - covariance.subs(z, value)*sp.diag(defect, terminal)).det()
            assert polynomial.eval(value)**2 == squared

        for row_indices in even_subsets(len(permuted_rows)):
            rows = tuple(permuted_rows[i] for i in row_indices)
            assert generate_word(covariance, defect, rows) == replica_word(covariance, defect, rows)

        reading = with_contacts(noise, permuted_rows, lambda rows: replica_word(covariance, defect, rows))
        raw_in = with_contacts(noise, permuted_rows, lambda rows: raw_word(incoming, rows))
        raw_out = with_contacts(noise, permuted_rows, lambda rows: raw_word(outgoing, rows))
        assert reading.subs(z, 0) == pfaffian(outgoing)*raw_in/pfaffian(incoming)**2
        assert reading.subs(z, 1) == raw_out/pfaffian(incoming)
        assert all(power % 2 == 0 and power >= radical for (power,), coefficient in sp.Poly(reading, z).terms()
                   if coefficient)
        print(f"radical {radical}: {polynomial.as_expr()}")
    print("27 determinant evaluations, 24 ordered word extractions, and all contact endpoints passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
