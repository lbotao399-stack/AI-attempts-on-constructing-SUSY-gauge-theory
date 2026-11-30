"""Replay the physical centered rows and their midpoint-pair identities exactly."""

from sympy import I, Matrix, Rational, kronecker_product, zeros


def midpoint_grams():
    # The square of each base is exp(E), allowing odd thermal periods.
    data = [
        (Rational(2, 3), [1 + I, 2]),
        (Rational(2, 3), [2, 1 - I]),
        (Rational(3, 4), [2, -1]),
        (Rational(1), [1, I]),
        (Rational(5, 4), [1, -1]),  # Zero full weight; both planes remain.
        (Rational(3, 2), [2 - I, -1 + I]),
        (Rational(5, 3), [1, 3 * I]),
    ]
    return [(base, (Matrix(row) * Matrix(row).H).applyfunc(lambda x: x.expand()))
            for base, row in data]


def check_period(period, gap):
    data = midpoint_grams()
    full = Matrix([1, 1])
    electric = Matrix([1, 0])
    tensor = kronecker_product

    def grams(time):
        power = period - 2 * time
        plus = sum((b**power * g for b, g in data), zeros(2))
        minus = sum((b**(-power) * g.conjugate() for b, g in data), zeros(2))
        return plus, minus

    plus, minus = grams(gap)
    before, after = grams(gap - 1), grams(gap + 1)
    dp, dm = ((later - earlier) / 2 for earlier, later in zip(before, after))
    direct = -(tensor(dp, minus.conjugate()) + tensor(plus, dm.conjugate())
               + tensor(dm.conjugate(), plus) + tensor(minus.conjugate(), dp))
    pair_form = zeros(4)
    denominator, numerator, weight = 0, 0, 0
    for bi, gi in data:
        si = (bi**2 - bi**-2) / 2
        ai = (full.T * gi * full)[0].expand()
        for bj, gj in data:
            sj = (bj**2 - bj**-2) / 2
            orientation = (bi / bj)**(period - 2 * gap)
            kernel = (si - sj) * (orientation - 1 / orientation)
            assert kernel >= 0
            pair_form += kernel * tensor(gi, gj)
            aj = (full.T * gj * full)[0].expand()
            if bi <= bj or not ai or not aj:
                continue
            di = ((electric.T * gi * full)[0]).as_real_imag()[0] / ai
            dj = ((electric.T * gj * full)[0]).as_real_imag()[0] / aj
            pair_weight = 2 * ai * aj * kernel
            weight += pair_weight
            denominator += pair_weight * (si * di - sj * dj) / (si - sj)
            numerator += pair_weight * si * sj * (di - dj) / (si - sj)

    assert (direct - pair_form).applyfunc(lambda x: x.expand()) == zeros(4)
    assert direct.applyfunc(lambda x: x.expand()).is_positive_definite
    assert (tensor(full, full).T * direct * tensor(full, full))[0].expand() == weight
    p, q, ep, em = [(full.T * g * full)[0].expand() for g in (plus, minus, dp, dm)]
    fp, fm = [g[0, 0] - g[1, 1] for g in (dp, dm)]
    tau1 = (ep + fp + em + fm) / 2
    tau2 = (ep + fp - em - fm) / 2
    assert numerator == (ep - em) * tau1 - (ep + em) * tau2
    assert denominator == (p - q) * tau2 - (p + q) * tau1
    assert weight == (p - q) * (ep - em) - (p + q) * (ep + em)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    periods = [18, 21, 24, 27, 30]
    for period in periods:
        check_period(period, period // 3)
    print("Five thermal periods passed the two secants and full complex tensor identity.")
