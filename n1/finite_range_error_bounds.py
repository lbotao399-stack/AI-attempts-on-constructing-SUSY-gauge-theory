"""Exact certificates for finite-range Ward-error estimates.

No floating-point numbers or Grassmann absolute values are used. The tests
certify (i) the complete positive lattice-tail formula, including dimensions
4, 8, and 12; (ii) weighted composition after changing an action anchor;
(iii) a nonzero truncation error for an exact exponentially decaying
convolution identity, with periodization checks. The convolution example is
an algebraic control, not an evaluator for Craig's actual SUSY kernels.

Run: python3 -I -B n1/finite_range_error_bounds.py
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb

from sympy import cancel, symbols


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def shell_count(dimension, radius):
    if radius == 0:
        return 1
    return sum(
        2**j * comb(dimension, j) * choose(radius - 1, j - 1)
        for j in range(1, dimension + 1)
    )


def positive_tail(dimension, radius, t):
    return t**(radius + 1) * sum(
        2**j * comb(dimension, j)
        * sum(choose(radius, j - 1 - k) * t**k / (1 - t)**(k + 1)
              for k in range(j))
        for j in range(1, dimension + 1)
    )


def verify_tails():
    t = symbols("t")
    checked = 0
    for dimension in (1, 2, 4, 8, 12):
        for radius in (0, 1, 2, 5, 12):
            exact_difference = ((1 + t) / (1 - t))**dimension - sum(
                shell_count(dimension, s) * t**s for s in range(radius + 1)
            )
            assert cancel(exact_difference - positive_tail(dimension, radius, t)) == 0
            checked += 1

    # Direct shell enumeration is independent of the generating-function proof.
    for dimension in range(1, 5):
        for radius in range(4):
            count = sum(
                sum(abs(x) for x in vector) == radius
                for vector in product(range(-radius, radius + 1), repeat=dimension)
            )
            assert count == shell_count(dimension, radius)

    # A numerical *rational* tail in the highest required dimension. Positive
    # terms make it strictly decrease as the finite-range radius increases.
    t_exact = Fraction(1, 4)
    tails = [positive_tail(12, radius, t_exact) for radius in range(9)]
    assert all(tails[i] > tails[i + 1] > 0 for i in range(8))
    assert all(
        tails[radius] - tails[radius + 1]
        == shell_count(12, radius + 1) * t_exact**(radius + 1)
        for radius in range(8)
    )
    print(f"Exact positive lattice tails: {checked} rational-function identities, including dimension 12.")
    print(f"T_12(8, 1/4) = {tails[8]}")


def diameter(points):
    return max(abs(x - y) for x in points for y in points)


def weighted_norm(kernel, weight=Fraction(1)):
    return sum(abs(value) * weight**diameter((0,) + key)
               for key, value in kernel.items())


def compose_at_action_anchor(action, variation):
    """A cubic action and quadratic variation give a quartic density.

    Old action sites: (0,r1,r2); inserted sites: (t1,t2). The old output
    site is no longer external. Reanchor at t1 and sum the internal shift.
    """
    output = defaultdict(Fraction)
    for (r1, r2), left in action.items():
        for (t1, t2), right in variation.items():
            new_key = (r1 - t1, r2 - t1, t2 - t1)
            output[new_key] += left * right
            assert diameter((0,) + new_key) <= (
                diameter((0, r1, r2)) + diameter((0, t1, t2))
            )
    return {key: value for key, value in output.items() if value}


def verify_reanchoring():
    action = {
        (r, s): Fraction((r + 2) * (s - 1), 1 + abs(r) + abs(s))
        for r, s in product(range(-2, 3), repeat=2)
        if (r + 2) * (s - 1)
    }
    variation = {
        (r, s): Fraction((1 if (r + s) % 2 == 0 else -1) * (2 * r - s + 1),
                         2 + abs(r - s))
        for r, s in product(range(-2, 3), repeat=2)
        if 2 * r - s + 1
    }
    output = compose_at_action_anchor(action, variation)
    assert output
    for weight in (Fraction(1), Fraction(3, 2), Fraction(2)):
        assert weighted_norm(output, weight) <= (
            weighted_norm(action, weight) * weighted_norm(variation, weight)
        )

    # Check the coordinate bijection used in the proof, not just the bound.
    for r1, r2, t1, t2 in product(range(-2, 3), repeat=4):
        new = (r1 - t1, r2 - t1, t2 - t1)
        assert (new[0] + t1, new[1] + t1, t1, new[2] + t1) == (r1, r2, t1, t2)

    # Negative control: an anchored-distance-sum weight is not submultiplicative
    # under substitution. A field at 2 is replaced by three fields at 2.
    old_star, variation_star, new_star = 2, 0, 6
    assert 2**new_star > 2**old_star * 2**variation_star
    assert diameter((0, 2, 2, 2)) == diameter((0, 2)) + diameter((0, 0, 0, 0))
    print("Exact reanchoring/composition: diameter weight passes; naive anchored-star weight fails.")


def convolution(left, right):
    output = defaultdict(Fraction)
    for i, a in left.items():
        for j, b in right.items():
            output[i + j] += a * b
    return dict(output)


def periodize(kernel, period):
    output = defaultdict(Fraction)
    for displacement, coefficient in kernel.items():
        output[displacement % period] += coefficient
    return dict(output)


def circular_convolution(left, right, period):
    output = defaultdict(Fraction)
    for i, a in left.items():
        for j, b in right.items():
            output[(i + j) % period] += a * b
    return dict(output)


def verify_nonzero_ward_defect():
    """Scalar coefficient control of the exact free identity D R = B H.

    D=1, B_n=H_n=t^|n|, and R=B*H are known at every integer n. Independent
    finite-range truncation breaks the identity. This checks actual nonzero
    residuals and their tail bounds, without calling them N=1 SUSY kernels.
    """
    t = Fraction(1, 2)
    total_b = (1 + t) / (1 - t)
    total_r = total_b**2
    constant = 2 * t**2 / (1 - t**2)

    def exact_r(n):
        return t**abs(n) * (abs(n) + 1 + constant)

    # Derive the complete, untruncated sum by splitting the line into
    # j<0, 0<=j<=n, and j>n. No infinite image cutoff is used.
    for n in range(8):
        interior = sum(t**abs(j) * t**abs(n - j) for j in range(n + 1))
        two_tails = 2 * t**(n + 2) / (1 - t**2)
        assert exact_r(n) == interior + two_tails

    positive_defects = 0
    for radius in range(7):
        b = {n: t**abs(n) for n in range(-radius, radius + 1)}
        r = {n: exact_r(n) for n in range(-radius, radius + 1)}
        product_kernel = convolution(b, b)
        defect = {n: r.get(n, 0) - product_kernel.get(n, 0)
                  for n in set(r) | set(product_kernel)}
        defect_norm = sum(abs(x) for x in defect.values())
        assert defect_norm > 0
        positive_defects += 1

        tail_b = total_b - sum(b.values())
        tail_r = total_r - sum(r.values())
        assert tail_b == 2 * t**(radius + 1) / (1 - t)
        # The product difference is controlled using one full and one
        # truncated factor, exactly as in the Ward-error decomposition.
        bound = tail_r + total_b * tail_b + sum(b.values()) * tail_b
        assert defect_norm <= bound

        for period in (1, 2, 3, 5, 11, 17):
            b_periodic = periodize(b, period)
            r_periodic = periodize(r, period)
            product_periodic = circular_convolution(b_periodic, b_periodic, period)
            actual = {n: r_periodic.get(n, 0) - product_periodic.get(n, 0)
                      for n in range(period)}
            predicted = periodize(defect, period)
            assert all(actual[n] == predicted.get(n, 0) for n in range(period))
            assert sum(abs(x) for x in actual.values()) <= defect_norm
    print(f"Nonzero Ward-defect controls: {positive_defects} radii, six torus periods each, all exact bounds pass.")


if __name__ == "__main__":
    verify_tails()
    verify_reanchoring()
    verify_nonzero_ward_defect()
    print("All exact finite-range error certificates passed.")
