"""Check the oriented whole-pair expansion on a complex frame with fixed fine marks."""
from itertools import combinations
from math import prod

from sympy import I, Matrix, Rational, diag, expand, eye, zeros


def pfaffian(matrix):
    if not matrix.rows:
        return 1
    value = 0
    for col in range(1, matrix.cols):
        indices = [i for i in range(1, matrix.rows) if i != col]
        value += (-1)**(col - 1) * matrix[0, col] * pfaffian(matrix.extract(indices, indices))
    return expand(value)


def block_contact(entries):
    return diag(*(Matrix([[0, v], [-v, 0]]) for v in entries))


def test_source_expansion():
    values = (1, 3, 5)
    contact = block_contact(values)
    unitary = eye(6)
    for left, right in ((0, 3), (2, 5), (1, 4)):
        unitary[left, left] = unitary[right, right] = Rational(3, 5)
        unitary[left, right] = unitary[right, left] = 4*I/5
    unitary[0, :] *= I
    assert unitary.H * unitary == eye(6) and unitary.det() == I
    fine_map = Matrix(6, 8, lambda i, j: (3*i + 5*j + i*j) % 7 - 3 + I*((i + 2*j) % 3 - 1))
    fixed = eye(8)[:2, :]
    # Fixed marks are outside the unitary basis change on the six coarse slots.
    for p in (0, 1):
        transport = fixed[:2*p, :].col_join(fine_map)
        congruence = diag(eye(2*p), unitary)
        for last in (0, 7):
            fine = block_contact((1, 2, 3, last))
            pulled_back = (transport*fine*transport.T).applyfunc(expand)
            for strength in (0, 1, 2, I):
                total = pulled_back + diag(zeros(2*p), strength*contact)
                original = (congruence * total * congruence.T).applyfunc(expand)
                expected = 0
                for count in range(4):
                    for used in combinations(range(3), count):
                        left = list(range(2*p))
                        for pair in range(3):
                            if pair not in used:
                                left.extend((2*p + 2*pair, 2*p + 2*pair + 1))
                        expected += prod(strength*values[k] for k in used) * pfaffian(pulled_back.extract(left, left))
                assert expand(pfaffian(original) - I*expected) == 0


def test_undivided_saturation():
    # The two fine variables have zero precision. Their oriented vacuum vanishes.
    # Inserting both original fine rows gives the nonzero saturated coefficient.
    precision = zeros(2)
    assert pfaffian(precision) == 0
    coarse = Matrix([[1, I], [2, 1], [3, 0], [I, 2]])
    contact = block_contact((3, 5))
    for p in (0, 1):
        rows = eye(2)[:2*p, :].col_join(coarse)
        base = precision.row_join(rows.T).col_join((-rows).row_join(zeros(rows.rows)))
        full = base + diag(zeros(2 + 2*p), contact)
        result = 0
        for count in range(3):
            for used in combinations(range(2), count):
                left = list(range(2 + 2*p))
                for pair in range(2):
                    if pair not in used:
                        left.extend((2 + 2*p + 2*pair, 3 + 2*p + 2*pair))
                result += prod((3, 5)[k] for k in used) * pfaffian(base.extract(left, left))
        assert pfaffian(full) == expand(result) and expand(result) != 0


if __name__ == '__main__':
    test_source_expansion()
    test_undivided_saturation()
    print('16 exact complex frame tests and two zero-vacuum saturation tests passed.')
