"""Exact finite tests of backward factorial brackets and prediction."""
from fractions import Fraction as F
from itertools import product
from math import comb


def probabilities(gaps):
    coefficients = [F(1)]
    for gap in gaps:
        updated = [F(0)] * (len(coefficients) + 1)
        for degree, value in enumerate(coefficients):
            updated[degree] += gap * value
            updated[degree + 1] += (1 - gap) * value
        coefficients = updated
    return coefficients


def reading(count, order, x):
    if count == 0:
        return F(1)
    if count < order:
        return F(0)
    return -comb(count - 1, order - 1) * x**count


def brackets():
    cases = 0
    gaps_to_test = (F(0), F(1, 9), F(1, 2), F(1))
    for gaps in product(gaps_to_test, repeat=4):
        weights = probabilities(gaps)
        for x, order in product((F(1, 20), F(1, 4), F(9, 20)), (2, 4, 6)):
            moments = [sum(w * comb(j, l) * x**j for j, w in enumerate(weights) if j >= l)
                       for l in range(order + 1)]
            low = sum((-1)**l * moments[l] for l in range(order))
            assert low == sum(w * reading(j, order, x) for j, w in enumerate(weights))
            assert low <= weights[0] <= low + moments[order]
            assert 0 <= weights[0] - max(0, low) <= (x / (1 - x))**order
            assert sum(moments) <= sum(w * (2*x)**j for j, w in enumerate(weights)) <= 1
            if F(0) in gaps:
                assert weights[0] == 0 and low <= 0
            cases += 1
    return cases


def prediction():
    samples = [(F(1, 9), F(1, 9)), (F(0), F(1)), (F(0), F(0)),
               (F(1, 512), F(1)), (F(1), F(1)), (F(1, 2), F(1, 3))]
    weights = [F(i, 21) for i in range(1, 7)]
    cases = 0
    for x, order, h in product((F(1, 8), F(1, 4), F(4, 9)), (2, 4, 6), (F(1, 7), F(-1, 8))):
        loss = F(0)
        values = []
        for sample, w in zip(samples, weights):
            marks = probabilities(sample)
            readings = [reading(i, order, x) for i in range(len(marks))]
            value = sum(p*b for p, b in zip(marks, readings))
            cross = sum(marks[i]*marks[j]*(u-h)*(v-h)
                        for i, u in enumerate(readings) for j, v in enumerate(readings))
            assert cross == (value-h)**2
            loss += w*cross
            values.append(value)
        base = sum(w*v for w, v in zip(weights, values))
        within = F(0)
        discarded = F(0)
        for group in (range(3), range(3, 6)):
            mass = sum(weights[i] for i in group)
            mean = sum(weights[i]*values[i] for i in group)/mass
            within += sum(weights[i]*(values[i]-mean)**2 for i in group)
            discarded += mass*(mean-base)**2
        assert loss == within + discarded + (base-h)**2
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"{brackets()} exact factorial-bracket cases")
    print(f"{prediction()} exact signed two-list and variance cases")
    weights, x = probabilities((F(1, 9), F(1, 9))), F(1, 4)
    value = sum(w*x**j for j, w in enumerate(weights))
    assert value == F(1, 9) < x
    assert sum(j*w*x**j for j, w in enumerate(weights))/value == F(4, 3)
    assert sum(w*reading(j, 4, x) for j, w in enumerate(weights)) == F(1, 81)
