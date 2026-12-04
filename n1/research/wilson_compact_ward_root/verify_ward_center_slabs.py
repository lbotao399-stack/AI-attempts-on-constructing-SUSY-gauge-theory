"""Check the periodic center masks and the integer bounds used for the Ward rows."""

from fractions import Fraction
from itertools import combinations, product


def slab_counts(period, length, first, extra):
    # Each spatial parity class occurs precisely (N/2)^3 times on the even torus.
    faces = set()
    def link(clock, parity, axis):
        if axis == 0:
            return 0
        if clock in extra:
            return 1
        layer = (clock-first) % period
        if layer < length:
            return (layer + sum(parity[:axis-1])) % 2
        return 0

    def step(clock, parity, axis):
        if axis == 0:
            return (clock+1) % period, parity
        shifted = list(parity)
        shifted[axis-1] ^= 1
        return clock, tuple(shifted)

    for clock in range(period):
        for parity in product(range(2), repeat=3):
            for i, j in combinations(range(4), 2):
                ci, xi = step(clock, parity, i)
                cj, xj = step(clock, parity, j)
                flipped = (link(clock,parity,i) ^ link(ci,xi,j)
                           ^ link(cj,xj,i) ^ link(clock,parity,j))
                if flipped:
                    faces.add((clock, parity, i, j))
    temporal = sum(i == 0 for _, _, i, _ in faces)
    spatial = len(faces)-temporal
    assert spatial == 8*3*length
    assert temporal == 8*(3*length-1+6*len(extra))
    return faces


def check_period(period):
    lag = period // 3
    count = max(1, period // 24)
    src_extra = [4+2*j for j in range(count)]
    sink_extra = [lag+5+2*j for j in range(count)]
    for isolated in (src_extra, sink_extra):
        assert all(b-a >= 2 for a,b in zip(isolated, isolated[1:]))
    assert src_extra[-1] < lag-3 and sink_extra[-1] < period-2
    extra_times = [{t for clock in clocks for t in (clock-1, clock)}
                   for clocks in (src_extra, sink_extra)]
    assert extra_times[0].isdisjoint(extra_times[1])
    # Covers all faces meeting any private edge of any of the clover leaves.
    for t in (0, lag-1, lag, lag+1):
        incident_times = {(t+offset) % period for offset in (-2,-1,0,1)}
        assert all(incident_times.isdisjoint(times) for times in extra_times)
    if period % 2 == 0:
        source = slab_counts(period, 3, period-1, src_extra)
        sink = slab_counts(period, 5, lag-2, sink_extra)
        assert source.isdisjoint(sink)
        for changes, clocks in ((source, (0,)), (sink, (lag-1,lag,lag+1))):
            for t in clocks:
                for parity in product(range(2), repeat=3):
                    for i,j in combinations(range(4), 2):
                        assert (t, parity, i, j) in changes
                        if i == 0:
                            assert ((t-1) % period, parity, i, j) in changes
    assert 48*count >= period
    assert 5*count*period**3-6 >= 4*count*period**3


def main():
    for n in (36,39,42,45,48,72,93,96):
        check_period(n)
    assert 2**124 < 36**24
    assert 2593**768 < 2 * 2591**768
    assert 8 * (2304 * 36**3)**2 * 2592**2 < 2**80
    assert Fraction(34*36**3, 3) - Fraction(36**4, 64) - 80 > 500000
    assert 2**41 < 36**8
    assert 8 * 2304**2 * 2592**2 < 2**51
    assert 51 + 6*36 < Fraction(36**4, 512)
    assert Fraction(11,48)-Fraction(1,64)-Fraction(1,512) > Fraction(1,5)
    print("Eight periods: clock supports and mask counts passed.")
    print("N=36 error < 2^-500000; uniform exponent > 1/5.")


if __name__ == "__main__":
    main()
