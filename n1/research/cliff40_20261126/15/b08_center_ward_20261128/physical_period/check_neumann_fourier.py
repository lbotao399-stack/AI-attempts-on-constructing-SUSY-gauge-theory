"""Enclose the four-dimensional Neumann coefficient by counting closed lattice walks."""
from fractions import Fraction
from math import comb


def enclosure(orders=256):
    central = [comb(2*j, j) for j in range(orders+1)]
    total = 0
    for j in range(orders+1):
        # Choose positive steps per plane pair and then their ordered sign partners.
        split = sum(comb(j, i)**2 * central[i]*central[j-i] for i in range(j+1))
        total = 64*total + central[j]*split
    lower = Fraction(3*total, 2*64**orders)
    # The Fourier bound on the omitted 2j-step return is pi^2/(8j^2).
    upper = lower + Fraction(3,16*orders)*Fraction(22,7)**2
    return lower, upper


def check_time_perturbation():
    """Reverse the two-spin numerator while preserving every complete time row."""
    period, time = 36, 12
    diagonal = {}
    for spin in (-1, 1):
        for lag in range(1, period//2):
            pair = [Fraction(10+spin, 12)**lag, Fraction(8-spin, 12)**lag]
            diagonal[spin, lag] = pair
            diagonal[-spin, period-lag] = pair.copy()

    def slope(spin, difference):
        def entry(lag):
            e, b = diagonal[spin, lag]
            return e-b if difference else e+b
        return (entry(time+1)-entry(time-1))/2

    def numerator():
        return slope(1, False)*slope(-1, True)-slope(-1, False)*slope(1, True)

    before = numerator()
    assert before
    complete = {key: sum(row) for key, row in diagonal.items()}
    slopes = {spin: slope(spin, True) for spin in (-1, 1)}
    for spin, amount in slopes.items():
        for lag, change in ((time-1, amount), (time+1, -amount)):
            for key in ((spin, lag), (-spin, period-lag)):
                diagonal[key][0] += change
                diagonal[key][1] -= change
    assert all(sum(row) == complete[key] for key, row in diagonal.items())
    assert numerator() == -before


def check_free_contact():
    """One-axis cosine moments with the normalized periodic measure."""
    def cosine_mean(j):
        return Fraction(comb(j, j//2), 2**j) if j%2 == 0 else Fraction(0)

    def leaf(j):
        # cos(q)^j times cos(q/2)^2, with and without 4 sin(q/2)^2.
        return (cosine_mean(j)+cosine_mean(j+1))/2, cosine_mean(j)-cosine_mean(j+2)

    a, b = leaf(0)
    c, d = leaf(1)
    mass, cosine = 2*a*b, d*a+c*b
    assert (mass, cosine) == (Fraction(1,2), Fraction(1,8))
    gap = (4*mass-2*cosine)/16
    assert gap == Fraction(7,64)
    assert 1/(2+Fraction(3,4)*(8-gap/Fraction(1,8))) == Fraction(32,235)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable the exact certificate assertions")
    assert enclosure(1)[0] == Fraction(3,2)*(1+Fraction(1,8))
    lower, upper = enclosure()
    assert Fraction(1857,1000) < lower < upper < Fraction(1867,1000)
    contact = (1-Fraction(12,25)/lower)/8
    assert contact > Fraction(927,10000)
    check_time_perturbation()
    check_free_contact()
    print(f"{lower*10**7//1} < 10^7 times the Neumann coefficient < {-(-upper*10**7//1)}")
    print("The lower Hermitian-part coefficient at the negative test exceeds 927/10000.")
    print("Both thermal images, complete rows, numerator reversal and free contact 32/235 passed.")
