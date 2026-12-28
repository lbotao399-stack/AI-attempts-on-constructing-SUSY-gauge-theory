#!/usr/bin/env python3
"""Independent finite determinant-polynomial control; no physical RG claim.

Reviewer: OpenAI Codex (GPT-6), /root/review_higher_jets.
Source/base: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
Uses no functions from the author's inverse-jet verifier.
"""
from fractions import Fraction as F
from math import factorial


def multiply(a, b, degree):
    return [sum(a[j] * b[k-j] for j in range(k+1))
            for k in range(degree+1)]


def reciprocal(a, degree):
    b = [1 / a[0]]
    for k in range(1, degree+1):
        b.append(-sum(a[j] * b[k-j] for j in range(1, k+1)) / a[0])
    return b


def main():
    controls = 0
    for r in range(1, 7):
        for n in (1, 2, 7):
            degree = 2*r
            price = [F(0)] * (degree+1)
            for k in range(1, r+1):
                price[2*k] = F((-1)**(k+1) * n**(2*k), factorial(2*k))
            perturbation = [F(1, 11)] + [F(0)] * degree
            for _ in range(r):
                perturbation = multiply(perturbation, price, degree)

            # M(t)=[[2+t,t],[t,3-t]], tr M=5, det M=6+t-2t^2.
            # det(M+e I)/det M = 1+(5e+e^2)/det M.
            determinant = [F(6), F(1), F(-2)] + [F(0)] * (degree-2)
            square = multiply(perturbation, perturbation, degree)
            ratio_minus_one = multiply(
                [5*perturbation[k]+square[k] for k in range(degree+1)],
                reciprocal(determinant, degree), degree)
            logarithm = [F(0)] * (degree+1)
            power = [F(1)] + [F(0)] * degree
            for j in range(1, degree+1):
                power = multiply(power, ratio_minus_one, degree)
                logarithm = [logarithm[k] + F((-1)**(j+1), j)*power[k]
                             for k in range(degree+1)]
            assert all(value == 0 for value in logarithm[:degree])
            # Sixfold duplication to 12 coordinates followed by Majorana 1/2.
            actual = 3 * logarithm[degree] * factorial(degree)
            expected = 3 * F(5, 6) * F(1, 11) * F(n**degree, 2**r) * factorial(degree)
            assert actual == expected, (r, n, actual, expected)
            controls += 1
    assert controls == 18
    print('PASS: 18 independent determinant-polynomial leading-jet controls; '
          'varying noncommuting 2x2 reference, embedded in 12 coordinates')


if __name__ == '__main__':
    main()
