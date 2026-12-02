"""Exact finite checks for conditional candidate means and stopped Ward rewards."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, isqrt, prod


def shift(site, axis, step, period):
    result = list(site)
    result[axis] = (result[axis] + step) % period
    return tuple(result)


def check_plaquettes(period):
    sites = range(period)
    selected = set()
    for center in product(range(1, period, 3), repeat=4):
        selected.add((shift(center, 0, 1, period), 1))
        selected.add((shift(center, 0, -1, period), 2))
    assert len(selected) == 2 * period**4 // 81
    incidences = 0
    for site in product(sites, repeat=4):
        for first, second in combinations(range(4), 2):
            edges = ((site, first), (site, second),
                     (shift(site, first, 1, period), second),
                     (shift(site, second, 1, period), first))
            count = sum(edge in selected for edge in edges)
            assert count <= 1
            incidences += count
    assert incidences == 6 * len(selected)
    return len(selected), 6 * period**4


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for count in range(total + 1):
        for rest in compositions(total - count, parts - 1):
            yield (count, *rest)


def pool_test(size):
    # Unequal Wilson probabilities, both Pfaffian orientations and a marked event.
    law = (F(1, 10), F(2, 10), F(3, 10), F(4, 10))
    pf = (-7, 2, -3, 5)
    raw = (F(5, 3), F(-2), F(1, 3), F(-7, 2))
    vacuum = sum(q * abs(p) for q, p in zip(law, pf))
    physical = [q * abs(p) / vacuum for q, p in zip(law, pf)]
    accum = [F(0), F(0)]
    second = [F(0), F(0)]
    choices = 0
    for counts in compositions(size - 1, len(law)):
        multiplicity = factorial(size - 1) // prod(factorial(c) for c in counts)
        probability = multiplicity * prod(q**c for c, q in zip(counts, law))
        for initial, initial_probability in enumerate(physical):
            copies = list(counts)
            copies[initial] += 1
            denominator = sum(c * abs(p) for c, p in zip(copies, pf))
            for mark in (0, 1):
                observed = sum(c * n for i, (c, n) in enumerate(zip(copies, raw))
                               if i % 2 == mark) / denominator
                weight = probability * initial_probability
                accum[mark] += weight * observed
                second[mark] += weight * observed**2
            choices += 1
    target = sum(q * n for q, n in zip(law, raw)) / vacuum
    for mark in (0, 1):
        assert accum[mark] == sum(q * n for i, (q, n) in enumerate(zip(law, raw))
                                  if i % 2 == mark) / vacuum
        assert second[mark] >= accum[mark]**2
    # A sampled stratum must retain its inverse selection probability.
    strata = (F(4, 5), F(1, 5))
    assert sum(freq * val / freq for freq, val in zip(strata, accum)) == target
    assert sum(val / freq for freq, val in zip(strata, second)) >= target**2
    return choices


def check_stopped_covariance():
    # A separate exact derivation by the first step. A down step leaves two
    # independent first-passage ladders, a hold leaves one, and an up step none.
    probs = (F(3, 10), F(1, 10), F(1, 10), F(1, 2))
    steps = (1, 0, -1, 0)
    rewards = ((F(2), F(-1), F(5), F(3)), (F(-4), F(7), F(2), F(3)),
               (F(1),) * 4)
    drift = sum(q * x for q, x in zip(probs, steps))
    count = [1 - x for x in steps]
    means = [sum(q * v for q, v in zip(probs, row)) / drift for row in rewards]
    covariance = []
    for r, row in enumerate(rewards):
        for s, col in enumerate(rewards):
            first_step = sum(
                prob * (y * z + k * (y * means[s] + z * means[r])
                        + k * (k - 1) * means[r] * means[s])
                for prob, y, z, k in zip(probs, row, col, count)
            ) / drift
            stopped = sum(prob * (y - means[r] * x) * (z - means[s] * x)
                          for prob, y, z, x in zip(probs, row, col, steps)) / drift
            assert first_step - means[r] * means[s] == stopped
            covariance.append(stopped)
    alpha = sum(prob * x*x for prob, x in zip(probs, steps))
    assert covariance[-1] == (alpha - drift**2) / drift**3
    assert means[-1] == 1 / drift
    return len(covariance)


def check_reciprocal():
    # Rational step sizes suffice to check the finite product telescoping;
    # at perfect-square indices these agree with the note's real c_i.
    for d in (F(-2, 3), F(1), F(5, 2)):
        partial = F(0)
        rem = F(1)
        prob_mass = mean_cost = F(0)
        for j in range(1, 41):
            step_size = F(1, isqrt(j))
            partial += step_size * rem
            rem *= 1 - step_size * d**2
            assert partial == (1 - rem) / d**2
            prob = F(4, j * (j + 1) * (j + 2))
            prob_mass += prob
            mean_cost += j * prob
            assert 1 - prob_mass == F(2, (j + 1) * (j + 2))
            assert 2 - mean_cost == F(4, j + 2)


if __name__ == '__main__':
    fixed = [check_plaquettes(n) for n in (3, 6, 9, 12)]
    assert F(1, 1458) - F(1, 2592) == F(7, 23328)
    assert F(11, 50) < F(1, 4) and F(2, 9) < F(1, 4)
    assert F(1, 11) + F(10, 11) * F(21, 10) == 2
    print('fixed cells (selected links, checked periodic plaquettes):', fixed)
    print('weighted candidate compositions with distinguished physical draw:',
          {k: pool_test(k) for k in (5, 9)})
    print('stopped first-step covariances:', check_stopped_covariance())
    check_reciprocal()
    print('reciprocal and stopping probability telescopes: 120')
