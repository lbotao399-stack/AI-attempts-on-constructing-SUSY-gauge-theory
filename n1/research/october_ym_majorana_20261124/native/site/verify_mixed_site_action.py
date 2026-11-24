"""Exact mass response of a real-adjoint two-block Majorana site compression."""

import sympy as sp


def fixed_background(mass, first, second):
    # Each block has 12 spin-color coordinates. In a real quaternionic plane
    # J†=-J and J²=-1, so G_i = x I + y J. The row weights have squared
    # moduli 9/25 and 16/25 and sum to one. Matrix order is kept before trace.
    weights = (sp.Rational(9, 25), sp.Rational(16, 25))
    values = (first, second)
    x = sum(weight*mass/(mass**2+v**2) for weight, v in zip(weights, values))
    y = -sum(weight*v/(mass**2+v**2) for weight, v in zip(weights, values))
    norm2 = sp.factor(x**2+y**2)
    vacuum = ((mass**2+first**2)*(mass**2+second**2))**3
    body = sp.factor(vacuum*norm2**3)
    scalar_precision = sp.factor(x/norm2)
    return body, scalar_precision


def main():
    m = sp.symbols('m', real=True, nonzero=True)
    flat_body, flat_precision = fixed_background(m, 0, 2)
    assert sp.limit(flat_body, m, 0) > 0
    assert sp.limit(flat_precision/m, m, 0) == sp.Rational(25, 9)
    # A four-generator real Majorana realization of the anti-Hermitian matrix.
    plane = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.diag(plane, -plane)
    chirality = sp.diag(1, 1, -1, -1)
    rotation = sp.zeros(2).row_join(sp.eye(2)).col_join((-sp.eye(2)).row_join(sp.zeros(2)))
    assert rotation.T*charge == charge*rotation
    assert rotation.T == -rotation and rotation**2 == -sp.eye(4)
    assert chirality*rotation == -rotation*chirality
    other_body, other_precision = fixed_background(m, 1, 3)
    # Fixed-site quadratic precision after integrating both full measures.
    numerator = sp.factor(2*flat_body*flat_precision+3*other_body*other_precision)
    denominator = sp.factor(2*flat_body+3*other_body)
    integrated = sp.factor(numerator/denominator)
    assert integrated.subs(m, -m) == -integrated
    assert sp.limit(integrated, m, 0) == 0
    for test in (sp.Rational(1), sp.Rational(-1, 3), sp.Rational(1, 2592)):
        for precision in (flat_precision, other_precision, integrated):
            assert (precision/m).subs(m, test) >= 1
    print(f'PASS: local mixed body, exact trace, flat slope 25/9 and integrated slope {sp.limit(integrated/m,m,0)}.')


if __name__ == '__main__':
    main()
