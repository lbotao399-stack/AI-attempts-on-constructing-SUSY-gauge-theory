"""Exact invariant differential operators for the two central toron residues."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, prod

from mpmath import iv
from sympy import Matrix, QQ, Rational, binomial
from sympy.polys.rings import ring


def invariants():
    _, *entries = ring([f'p{i}{j}' for i in range(3) for j in range(4)], QQ)
    p = [entries[i:i + 4] for i in range(0, 12, 4)]
    radius = sum(x**2 for x in entries)
    quartic = sum((p[i][s]*p[j][t] - p[i][t]*p[j][s])**2
                  for i, j in combinations(range(3), 2)
                  for s, t in combinations(range(4), 2))
    minors = []
    for cols in combinations(range(4), 3):
        minor = 0
        for perm in permutations(range(3)):
            inversions = sum(perm[i] > perm[j] for i, j in combinations(range(3), 2))
            minor += (-1)**inversions * prod(p[i][cols[perm[i]]] for i in range(3))
        minors.append(minor**2)
    return radius, quartic, sum(minors), minors[-1], sum(row[0]**2 for row in p)


def pairing(left, right):
    return sum(coefficient * right.get(powers, 0) * prod(factorial(k) for k in powers)
               for powers, coefficient in left.items())


def dual(basis, values):
    gram = Matrix([[pairing(p, q) for q in basis] for p in basis])
    assert gram.is_positive_definite
    weights = gram.inv()*Matrix(values)
    assert gram*weights == Matrix(values)
    return tuple(weights)


def scalar_triangle_weights():
    axes = range(4)
    planes = tuple(combinations(axes, 2))
    # tr of a Clifford word in four dimensions. Equal neighboring generators
    # square to one. Sorting distinct generators contributes a minus sign.
    def trace(word):
        if any(word.count(i) % 2 for i in axes):
            return 0
        inversions = sum(a > b for j, a in enumerate(word) for b in word[j+1:])
        return 4*(-1)**inversions

    weights = []
    for triple in combinations(axes, 3):
        x = [Matrix.zeros(3, 1) for i in axes]
        for j, i in enumerate(triple):
            x[i] = Matrix.eye(3)[:, j]
        curvatures = {plane: x[plane[0]].cross(x[plane[1]]) for plane in planes}
        full, electric = 0, 0
        for left, middle, right in permutations(planes, 3):
            color = curvatures[left].dot(curvatures[middle].cross(curvatures[right]))
            sigma = -1 if 0 in middle else 1
            # The ordered scalar line in verify_toron_scalar_cancellation.py
            # uses -tr(sink @ inverse @ probe).
            value = -trace(left+middle+right)*sigma*color
            full += value
            if 0 in left:
                electric += value
        weights.append((full, electric))
    assert weights == [(8, 0), (8, 0), (8, 0), (-24, 0)]


def anisotropy():
    iv.dps = 40
    cutoff = 10
    value = iv.mpf(2)/3
    for labels in combinations_with_replacement(range(cutoff+1), 3):
        if not any(labels):
            continue
        multiplicity = 6*2**sum(n != 0 for n in labels) // prod(
            factorial(k) for k in Counter(labels).values())
        q = 2*iv.pi*iv.sqrt(sum(n*n for n in labels))
        x = iv.exp(-q)
        inverse_sinh = 2*x/(1-x*x)
        coth = (1+x*x)/(1-x*x)
        value += multiplicity*inverse_sinh*(8*coth-4/q)/3
    k = cutoff+1
    tail = 26*16*k*k/iv.exp(6*k)/(1-(iv.mpf(k+1)/k)**2/iv.exp(6))
    return value + iv.mpf([0, 1])*tail


def main():
    radius, quartic, sextic, spatial_minor, time_norm = invariants()
    # Exact sphere density below q=1/4. Only powers q^2, q^3, q^4 enter.
    density = [Rational(4, 27)*binomial(Rational(3, 2), j)*(-3)**j for j in (2, 3, 4)]
    angular = [factorial(j)*c for j, c in zip((2, 3, 4), density)]
    assert angular == [1, Rational(3, 2), Rational(27, 4)]
    # Three squared 2-by-2 minors, each with two products of disjoint
    # Gaussian squares of variance 1/2. The mixed products have zero mean.
    determinant_residue = 3*2*Rational(1, 2)**2
    ordinary = [angular[1], 3*angular[0]]
    harmonic = [angular[2], 4*angular[1], 12*angular[0], determinant_residue]
    quartic_weights = dual([radius**2, quartic], ordinary)
    octic_weights = dual([radius**4, radius**2*quartic, quartic**2, radius*sextic], harmonic)
    assert quartic_weights == (-Rational(1, 384), Rational(5, 288))
    assert octic_weights == (Rational(1, 983040), -Rational(7, 368640),
                             Rational(7, 102400), Rational(1, 153600))
    basis = [radius**4, radius**2*quartic, quartic**2, radius*sextic]
    scalar_triangle_weights()
    triangle = -8*(4*spatial_minor - sextic)
    for factor, expected in ((radius, 0), (time_norm, 1)):
        assert sum(w*pairing(p, factor*triangle) for w, p in zip(octic_weights, basis)) == expected
    print('Quartic differential weights:', quartic_weights)
    print('Octic differential weights:', octic_weights)
    unsigned = anisotropy()
    assert iv.mpf('0.73102338595296417918') < unsigned < iv.mpf('0.73102338595296417919')
    print('Limiting signed scalar angular factor:', -unsigned)

    # Independent orbital evaluation on normalized singular-value shapes.
    q = [Fraction(1, 4), Fraction(3, 16), Fraction(1, 3)]
    d = [0, 0, Fraction(1, 27)]
    assert [sum(s*w for s, w in zip(vals, (570, -800, Fraction(81, 2))))
            for vals in (q, [x*x for x in q], d)] == harmonic[1:]
    assert Matrix([[1, 1], [0, Rational(1, 4)]])*Matrix([-Rational(21, 2), 12]) == Matrix(ordinary)


if __name__ == '__main__':
    main()
