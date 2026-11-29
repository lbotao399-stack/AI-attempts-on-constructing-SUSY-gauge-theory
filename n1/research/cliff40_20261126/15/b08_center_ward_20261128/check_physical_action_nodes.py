"""Enclose the extremal tilted Haar nodes at physical stiffness. Requires python-flint 0.9."""

from math import comb

from flint import arb, arb_mat, ctx


def action_moments(z):
    # Haar angle density is (1-cos(2 theta))/pi; w=cos(theta).
    bessel = [z.bessel_i(n) for n in range(14)]
    coordinate = []
    for power in range(12):
        terms = []
        for j in range(power+1):
            n = power-2*j
            terms.append(comb(power, j)*(bessel[abs(n)] -
                         (bessel[abs(n+2)]+bessel[abs(n-2)])/2))
        coordinate.append(sum(terms)/2**power)
    return [sum((-1)**j*comb(k, j)*coordinate[j] for j in range(k+1))/coordinate[0]
            for k in range(12)]


def principal_minor(moments, trial, order):
    return arb_mat([[moments[i+j+1]-trial*moments[i+j] for j in range(order)]
                    for i in range(order)]).det()


def main():
    ctx.prec = 384
    brackets = {
        36: [(17389, 7724, 4253), (8707, 3868, 2130)],
        39: [(17010, 7556, 4161), (8517, 3783, 2083)],
        42: [(16674, 7406, 4078), (8349, 3708, 2042)],
    }
    for side, pairs in brackets.items():
        for scale, lower_nodes in enumerate(pairs, start=1):
            z = 24*scale*arb(side).log()
            moments = action_moments(z)
            for order, lower in zip((1, 3, 6), lower_nodes, strict=True):
                left, right = arb(lower)/10**6, arb(lower+1)/10**6
                assert all(principal_minor(moments, left, k) > 0 for k in range(1, order+1))
                assert principal_minor(moments, right, order) < 0
            print(f"N={side}, stiffness={scale}*beta, strict millionth intervals start at {lower_nodes}")


if __name__ == "__main__":
    main()
