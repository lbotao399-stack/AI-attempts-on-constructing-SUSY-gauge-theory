"""Exact finite change-of-density tests for distinct source and target masses."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def log_sum(weights, ratios):
    """Represent a rational linear combination of logarithms by prime valuations."""
    coeff = defaultdict(F)
    for weight, ratio in zip(weights, ratios, strict=True):
        assert ratio > 0
        for sign, number in ((1, ratio.numerator), (-1, ratio.denominator)):
            divisor = 2
            while divisor*divisor <= number:
                while number % divisor == 0:
                    coeff[divisor] += sign*weight
                    number //= divisor
                divisor += 1
            if number > 1:
                coeff[number] += sign*weight
    return {prime: value for prime, value in coeff.items() if value}


def check():
    pure = [F(1, 7), F(2, 7), F(4, 7)]
    masses = [F(-1, 4), F(0), F(1, 3)]
    modes = [(F(1, 8), 1), (F(3, 4), 2), (1, 3)]
    floor = F(1, 2)
    weights = [[F(1)]*3]
    signed = []
    for mass in masses:
        spectra = [(mass+x, mass+y) for x, y in modes]
        pf = [prod(pair) for pair in spectra]
        clipped = [prod(max(abs(x), floor) for x in pair) for pair in spectra]
        signed.append(pf)
        weights.extend(([abs(x) for x in pf], clipped))
    assert min(signed[0]) < 0 < min(signed[1])
    pairs = 0
    for source, target in product(weights, repeat=2):
        zsource = sum(w*s for w, s in zip(pure, source))
        ztarget = sum(w*t for w, t in zip(pure, target))
        ps = [w*s/zsource for w, s in zip(pure, source)]
        qt = [w*t/ztarget for w, t in zip(pure, target)]
        left = log_sum(ps, [p/q for p, q in zip(ps, qt)])
        right = log_sum(ps*2+[F(1)], source+[1/t for t in target]+[ztarget/zsource])
        assert left == right
        pairs += 1
    for pf in signed:
        ab = [abs(x) for x in pf]
        norm = sum(w*x for w, x in zip(pure, pf))
        abs_norm = sum(w*x for w, x in zip(pure, ab))
        assert norm > 0
        for target in weights:
            signed_mean = log_sum([w*x/norm for w,x in zip(pure,pf)], target)
            assert signed_mean == log_sum(
                [w*y/abs_norm * (abs_norm/norm) * (x/y)
                 for w,x,y in zip(pure,pf,ab)], target)
    return pairs


if __name__ == "__main__":
    print(check(), "ordered normalized mass-law pairs and 21 signed target logarithms passed")
