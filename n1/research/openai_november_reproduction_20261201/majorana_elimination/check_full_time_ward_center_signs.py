"""Construct dense temporal center masks and recount their four-dimensional curls."""
from fractions import Fraction
from itertools import combinations

import numpy as np


def spatial_pattern(period, coordinates):
    field = np.zeros((3, period, period, period), dtype=bool)
    for i in range(3):
        phase = sum(coordinates[:i], start=np.zeros_like(coordinates[i]))
        if period % 2:
            phase += (coordinates[i] == period-1) * sum(coordinates[i+1:])
        field[i] = phase % 2
    # Flipping a whole family at fixed x_i leaves every spatial curl unchanged.
    imbalance = 0
    for i in range(3):
        for j in range(period):
            layer = field[i].swapaxes(0, i)[j]
            value = layer.size - 2*int(layer.sum())
            if abs(imbalance-value) < abs(imbalance+value):
                layer ^= True
                value = -value
            imbalance += value
    assert abs(imbalance) <= period**2
    for i, j in combinations(range(3), 2):
        curl = field[i] ^ np.roll(field[j], -1, i) ^ np.roll(field[i], -1, j) ^ field[j]
        expected = np.ones_like(curl)
        if period % 2:
            expected &= ~((coordinates[i] == period-1) & (coordinates[j] == period-1))
        assert np.array_equal(curl, expected)
    return field


def counts(period, width, field, coordinates, axis, singles, pairs):
    shape = field.shape[1:]
    empty_space = np.zeros_like(field)
    empty_time = np.zeros(shape, dtype=bool)
    electric = magnetic = 0
    previous = empty_space
    previous_time = empty_time
    for h in range(width+2):
        space = (field ^ bool((h-1) % 2)) if 1 <= h <= width else empty_space.copy()
        time = empty_time.copy()
        if h == 2:
            for pair in range(pairs):
                time[3:5, 3+4*pair, 3] = True
        if 4 <= h <= width-1 and singles:
            inside = np.ones(shape, dtype=bool)
            for x in coordinates:
                inside &= (2 <= x) & (x <= period-3)
            indices = np.flatnonzero(inside & ((h+sum(coordinates)) % 2 == 0))[:singles]
            links = time if axis == 'temporal' else space[0]
            links.flat[indices] ^= True
            singles -= len(indices)
        faces = [space[i] ^ np.roll(space[j], -1, i) ^ np.roll(space[i], -1, j) ^ space[j]
                 for i, j in combinations(range(3), 2)]
        magnetic += sum(int(face.sum()) for face in faces)
        if h:
            electric += sum(int((previous[i] ^ space[i] ^ previous_time ^ np.roll(previous_time, -1, i)).sum())
                            for i in range(3))
        previous, previous_time = space, time
    assert singles == 0
    return magnetic, electric


def check(period):
    volume = period**4
    width = period//4+1
    assert width < period//3-2
    coordinates = np.indices((period,)*3)
    field = spatial_pattern(period, coordinates)
    base_m, base_e = counts(period, width, field, coordinates, 'temporal', 0, 0)
    assert base_m == width*(3*period**3-3*period*(period % 2))
    assert abs(base_e-3*width*period**3) <= period**2
    optimum = 2*(3*volume//4)+2
    excess = base_e+base_m-optimum
    pairs = next(n for n in range(3) if (excess-10*n) % 6 == 0)
    singles = (excess-10*pairs)//6
    high = counts(period, width, field, coordinates, 'temporal', singles, pairs)
    low = counts(period, width, field, coordinates, 'spatial', singles, pairs)
    assert high == (base_m, base_e-6*singles-10*pairs)
    assert low == (base_m-4*singles, base_e-2*singles-10*pairs)
    assert sum(high) == sum(low) == optimum
    probability = (Fraction(optimum, 2)-low[0])/(high[0]-low[0])
    assert 0 < probability < 1
    assert [probability*x + (1-probability)*y for x, y in zip(high, low, strict=True)] == [Fraction(optimum, 2)]*2
    # All affected plaquettes have base times 0 through width inclusive.
    affected = set(range(width+1))
    assert all((h+period//3+d) % period not in affected for h in affected for d in range(-2, 3))
    print(period, optimum, low, high, 'magnetic-rich probability', probability)


def check_first_period():
    period = 36
    profiles = [(5, 10, range(1, 9)), (3, 9, [*range(8), 24]),
                (5, 9, [*range(8), 34]), (3, 9, [*range(8), 19]),
                (3, 10, [*range(2, 9), 10]), (3, 9, [*range(7), 33, 34])]
    lags = {('B','B'): range(11,14), ('B','E'): range(10,14),
            ('E','B'): range(11,15), ('E','E'): range(10,15)}
    correlations = {(left,right,d): Fraction(0) for (left,right), gaps in lags.items() for d in gaps}
    x = np.indices((period,)*3)
    spatial = [(sum(x[:i+1]) % 2).astype(bool) for i in range(3)]
    checkerboard = (sum(x) % 2).astype(bool)
    for i, j in combinations(range(3), 2):
        assert (spatial[i] ^ np.roll(spatial[j],-1,i) ^ np.roll(spatial[i],-1,j) ^ spatial[j]).all()
    for i in range(3):
        assert 2*int(spatial[i].sum()) == period**3
        assert (checkerboard ^ np.roll(checkerboard,-1,i)).all()
    for weight, length, negative in profiles:
        transitions = {length-1, period-1}
        b = [1-2*(h < length) for h in range(period)]
        e = [0 if h in transitions else 1-2*(h in negative) for h in range(period)]
        assert not transitions.intersection(negative) and length+len(negative)+1 == 19
        values = {'B': b, 'E': e}
        for (left,right,d) in correlations:
            # At distinct transition times the temporal checkerboards are independent.
            assert d % period
            total = sum(v*values[right][(h+d)%period] for h,v in enumerate(values[left]))
            correlations[left,right,d] += Fraction(weight*total,22*period)
    assert sum(p[0] for p in profiles) == 22
    assert len(correlations) == 16 and set(correlations.values()) == {-Fraction(4,99)}
    print(period, 57*period**3, 'flips; all sixteen pair means', -Fraction(4,99))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_first_period()
    for n in (39, 42, 45, 48, 51, 54):
        check(n)
