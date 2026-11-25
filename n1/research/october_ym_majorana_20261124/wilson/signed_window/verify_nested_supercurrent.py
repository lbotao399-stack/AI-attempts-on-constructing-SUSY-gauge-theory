"""Check the two Majorana variations in the original split-current convention."""
from itertools import combinations

from sympy import diff, eye, kronecker_product, symbols, zeros
from sympy.physics.matrices import msigma


def main():
    gamma = [kronecker_product(msigma(3), eye(2))]
    gamma.extend(kronecker_product(msigma(2), msigma(k)) for k in (1, 2, 3))
    charge = gamma[0] * gamma[2]
    inverse = charge.inv()
    assert charge.T == -charge
    assert all(charge * matrix * inverse == -matrix.T for matrix in gamma)
    planes = tuple(combinations(range(4), 2))
    for i, j in planes:
        # Use the Hessians of four independent gauge-potential components.
        # Equal mixed derivatives impose exactly the linear Bianchi identity.
        jet = {(k, a, b): symbols(f'A{k}{a}{b}')
               for k in range(4) for a in range(4) for b in range(a, 4)}

        def hessian(k, a, b):
            return jet[k, min(a, b), max(a, b)]

        def field_derivative(k, m, n):
            return hessian(n, k, m) - hessian(m, k, n)

        bracket = zeros(4)
        for m, n in planes:
            blade = gamma[m] * gamma[n]
            for direction, derivative, sign in ((i, j, -1), (j, i, 1)):
                term = blade * inverse * gamma[direction].T
                bracket += sign * (term + term.T) * field_derivative(derivative, m, n)
        target = sum((-2 * gamma[k] * inverse * field_derivative(k, i, j)
                      for k in range(4)), zeros(4))
        assert (bracket - target).applyfunc(lambda entry: entry.expand()) == zeros(4)

    # For every spin pair the off-shell gluino residual factors through the
    # unprojected Dirac equation, with the same left multiplier in all axes.
    for alpha in range(4):
        for beta in range(alpha, 4):
            residual = [2 * (gamma[k] * inverse)[alpha, beta] * eye(4) for k in range(4)]
            for m, n in planes:
                blade = gamma[m] * gamma[n] * inverse
                for k, other, sign in ((n, m, -1), (m, n, 1)):
                    residual[k] += sign * (blade.row(beta).T * gamma[other].row(alpha)
                                          + blade.row(alpha).T * gamma[other].row(beta))
            multiplier = residual[0] * gamma[0]
            assert all(matrix == multiplier * gamma[k] for k, matrix in enumerate(residual))

    # Remove the common powers of pi and set the probe separation to one.
    x = symbols('x0:4', real=True)
    scalar = 1 / (4 * sum(coord**2 for coord in x))
    propagator = sum((gamma[i] * x[i] for i in range(4)), zeros(4)) / (
        2 * sum(coord**2 for coord in x)**2)
    def curvature(m, n, i, j):
        return (-int(n == j) * diff(scalar, x[m], x[i])
                + int(n == i) * diff(scalar, x[m], x[j])
                + int(m == j) * diff(scalar, x[n], x[i])
                - int(m == i) * diff(scalar, x[n], x[j]))
    positive_axis = dict(zip(x, (1, 0, 0, 0)))
    negative_axis = dict(zip(x, (-1, 0, 0, 0)))
    face = curvature(1, 2, 1, 2)
    assert face.subs(negative_axis) == 1
    at_origin = 6 * face.subs(negative_axis) * (
        gamma[1] * propagator.diff(x[2]) - gamma[2] * propagator.diff(x[1])).subs(negative_axis)
    at_gluino = -6 * face.subs(negative_axis) * sum(
        (gamma[m] * gamma[n] * curvature(m, n, 1, 2).subs(positive_axis)
         for m, n in planes), zeros(4))
    assert at_origin == 6 * gamma[1] * gamma[2] and at_gluino == -at_origin
    translated = sum((-2 * gamma[k] * inverse * diff(6 * face**2, x[k]).subs(negative_axis)
                      for k in range(4)), zeros(4))
    assert translated == -96 * gamma[0] * inverse
    print('Six curvature planes, ten symmetric Majorana spin pairs, both single-shell residues, and the double-shell translation coefficient passed.')


if __name__ == '__main__':
    main()
