"""Enclose the character tail and two-field sign threshold at the October pilot stiffness."""
from fractions import Fraction
from check_link_overlap import bessel_interval


def thresholds(nodes, length, stiffness=Fraction(183, 50)):
    lower, upper = bessel_interval(1, stiffness)
    first_omitted = 2*nodes + 15
    tail_lower = tail_upper = Fraction(0)
    period = 2*(nodes+1)
    for dimension in range(2, first_omitted):
        if dimension % period not in (1, period-1):
            continue
        lo, hi = bessel_interval(dimension, stiffness)
        tail_lower += dimension*(lo/upper)**length
        tail_upper += dimension*(hi/lower)**length
    # Include every higher dimension, irrespective of its residue.
    dimension = first_omitted
    hi = bessel_interval(dimension, stiffness)[1]
    ratio = Fraction(dimension+1, dimension)*(stiffness/(2*(dimension+1)))**length
    assert ratio < 1
    tail_upper += dimension*(hi/lower)**length/(1-ratio)
    assert 0 < tail_lower <= tail_upper < 1
    def two_field(tail):
        return 2*tail/(1+tail*tail)
    return two_field(tail_lower), two_field(tail_upper)


if __name__ == "__main__":
    for nodes in (1, 2, 3, 4, 6):
        lo, hi = thresholds(nodes, 4)
        scale = 1
        while lo*scale < 1000:
            scale *= 10
        unit = int(lo*scale)
        assert unit < lo*scale <= hi*scale < unit+1
        print(nodes, unit, unit+1, scale)
