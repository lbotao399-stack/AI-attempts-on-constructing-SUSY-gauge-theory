"""Exact finite relative determinant and saturation comparisons."""
from itertools import product
from sympy import Matrix, Rational, diag, eye


def circle(scale):
    if scale is None:
        return Matrix.zeros(2)
    return Matrix([[1, -scale], [scale, 1]]) / (1 + scale**2)


def comparisons():
    count = 0
    vectors = [(1, 0), (0, 1), (Rational(3, 5), Rational(4, 5))]
    choices = product(product((None, 0, 2, 32), repeat=2), vectors, vectors)
    for scales, first, second in choices:
        blocks = [circle(scale) for scale in scales]
        operator = diag(*blocks)
        columns = Matrix([[first[0], 0], [0, second[0]], [first[1], 0], [0, second[1]]])
        source = columns * columns.T
        for t, v in product((Rational(1, 9), Rational(1, 1024)),
                            (Rational(1, 4), Rational(1, 2))):
            # Kramers duplication yields the original positive square root.
            top = abs((operator + t*source).det()) / (1+t)**2
            massive = abs((v*eye(4) + (1-v)*operator).det())
            bound = massive * ((1+t/v)/(1+t))**2
            image_factors, deep_count = [], 0
            threshold = Rational(1, 16)
            for i, block in enumerate(blocks):
                squared_gap = block[0, 0]
                assert (block.T * block)[0, 0] == squared_gap
                denominator = v*v + (1-v*v)*squared_gap
                q = (source[2*i, 2*i] + source[2*i+1, 2*i+1]) / 2
                factor = (squared_gap + (2*t*squared_gap + t*t)*q) / denominator
                image_factors.append(factor)
                deep_count += int(bool(squared_gap <= threshold**2))
            for first_selected, second_selected in product((False, True), repeat=2):
                first_factor = image_factors[0] if first_selected else 1
                second_factor = image_factors[1] if second_selected else 1
                assert top <= bound * first_factor * second_factor
                count += 1
            assert top <= bound * ((threshold+t)/v)**(2*deep_count)
            count += 1
    return count


def saturation():
    for root_size in range(32, 512):
        size = root_size**2
        t, v = Rational(1, size), Rational(1, root_size)
        vacuum = t*t/size
        massive = vacuum + v*v
        top = vacuum + t*t/(1+t)**2
        assert top/vacuum == 1 + size/(1+t)**2
        assert massive/vacuum == 1 + size*(v/t)**2
    return 480


if __name__ == "__main__":
    print(f"{comparisons()} exact transported-image and relative determinant cases")
    print(f"{saturation()} exact saturation normalization cases")
    assert 4 + Rational(4, 10**9) < 4 + Rational(3, 10**8)
    assert 8*(1 - Rational(99, 100)) + Rational(6, 10**8) > Rational(3, 50)
