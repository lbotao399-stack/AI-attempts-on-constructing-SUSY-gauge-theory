"""Exact exponent checks in nested_scales.md; no RG estimates certified."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from unittest import TestCase, main


class TestExponents(TestCase):
    def test_singleton_change(self):
        count = 0
        for twice in [6, 7, 8, 13, 32, 87, 101, 198, 10**5]:
            w = F(twice, 2)
            for eta in (F(1, 2), F(1, 8), F(1, 1000)):
                alpha = eta/(1001*(w+10))
                # (6) and (7), paying the root count and subpower costs.
                release = w+alpha+12*alpha-(w+eta)/((1+alpha)*(1+2*alpha))
                self.assertLess(release, -eta/2)
                # Single output, temporary radius. Use polynomial costs
                # at s>q_i, including unrestricted root count.
                A = 2*w+21
                self.assertLess(w+alpha+5-A, -5)
                # Nonlinear product at a level carrying resolved labels.
                self.assertLess(12*alpha+alpha-eta/2, -eta/4)
                # Reweighting after switching to the common scale.
                C3 = A+2+A/alpha
                self.assertLessEqual(A-alpha*(C3-A-1), 0)
                # Fine cover gain for the switch to (8).
                self.assertGreater(1-1/(1+alpha)**2-alpha/2, alpha/2)
                count += 1
        print(count, "singleton exponent choices")

    def test_cluster_weights(self):
        for k in range(1, 8):
            for b2 in (8, 9, 11, 23, 70, 1000):
                b = F(b2, 2)
                for bp in (b, b-F(1, 2)):
                    theta = bp+F(99, 100)
                    self.assertGreater(theta-F(1, 200), b+F(9, 20))
                    self.assertLessEqual(30*k+3*(bp+1), 60*(b+k+1))
                    # Subset terms in (14), powers in the final coefficient.
                    for s in range(k):
                        self.assertGreaterEqual((k-s)*theta, theta-F(1, 200))
                    # (15) and the bound for removing the remaining smear.
                    self.assertLess(30+5*(b+1), 50*(b+1))
                    p = 4*(int(b)+3)
                    self.assertLess(p+2+b, 70*(b+k+1))
                    self.assertGreater(p+1-F(1, 20), b+F(2, 5))

    def test_minima(self):
        # Sharp cost in the gluing argument for far exteriors and
        # close subclusters cannot be replaced by a common min gap.
        rng = Random(305)
        for _ in range(250):
            x = rng.sample(range(1, 16), 4)
            y = rng.sample(range(20, 50), 4)
            z = rng.sample(range(60, 800), 3)
            vals = {i: F(i, 1000) for i in x+y+z}
            weights = {i: rng.randint(1, 50) for i in vals}

            def cost(a, active, t=F(1)):
                v = F(1)
                for i in a:
                    d = min([t]+[abs(vals[i]-vals[j]) for j in a+active if i != j])
                    v *= d**(-weights[i]-1)
                return v
            self.assertLessEqual(cost(y+z, x), cost(y, [], F(1, 600))*cost(z, x+y))

    def test_normal_directions(self):
        # d^A kills the complete center, and its sums give the
        # directions of every subsequent merge, including unequal weights.
        for mult in [(1, 1, 1, 1, 1), (1, 5, 2, 4, 7), (8, 1, 9, 13, 2)]:
            n, total = len(mult), sum(mult)
            normal = [[F(i == j)-F(mult[i], total) for j in range(n)] for i in range(n)]
            self.assertTrue(all(sum(v*m for v, m in zip(row, mult, strict=True)) == 0
                                for row in normal))
            for k in range(1, n):
                for subset in combinations(range(n), k):
                    b = sum(mult[i] for i in subset)
                    merged = [sum(normal[i][j] for i in subset) for j in range(n)]
                    self.assertEqual(merged, [F(j in subset)-F(b, total) for j in range(n)])


if __name__ == "__main__":
    main()
