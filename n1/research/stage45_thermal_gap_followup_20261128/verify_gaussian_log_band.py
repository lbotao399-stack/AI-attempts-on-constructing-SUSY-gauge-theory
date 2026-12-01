"""Replay identities behind the Gaussian log-band pulse calculation."""

from itertools import product
from math import erfc, exp, log, log1p, pi, prod, sqrt

import numpy as np


def shift(site, direction, displacement, period):
    coordinates = list(site)
    coordinates[direction] = (coordinates[direction] + displacement) % period
    return tuple(coordinates)


def backward(values, direction, period):
    keys = set(values) | {shift(key, direction, 1, period) for key in values}
    result = {}
    for key in keys:
        difference = values.get(key, 0) - values.get(shift(key, direction, -1, period), 0)
        if difference:
            result[key] = difference
    return result


def sparse_curl(center, width, period):
    def cutoff(x):
        return width**2 if abs(x) <= width else (2 * width - abs(x))**2

    values = {}
    for x in product(range(1 - 2 * width, 2 * width), repeat=4):
        value = x[1] * prod(cutoff(coord) for coord in x)
        if value:
            location = tuple((u + v) % period for u, v in zip(x, center))
            values[location] = value
    first = backward(values, 1, period)
    second = {key: -value for key, value in backward(values, 0, period).items()}
    return first, second


def energy_pairing(one, other, period):
    answer = 0
    for a, b in zip(one, other):
        for axis in range(4):
            diff_a = backward(a, axis, period)
            diff_b = backward(b, axis, period)
            answer += sum(value * diff_b.get(key, 0) for key, value in diff_a.items())
    return answer


def check_exact_pulses():
    width = 3
    period = 16 * width + 1
    centers = ((0, 0, 0, 0), (8 * width, 0, 0, 0))
    pulses = [sparse_curl(z, width, period) for z in centers]
    for z, (a, b) in zip(centers, pulses):
        assert backward(a, 0, period) == {
            key: -value for key, value in backward(b, 1, period).items()
        }
        assert a[z] == width**8
        assert b.get(z, 0) == 0
        assert all(sum(field.values()) == 0 for field in (a, b))
    one, other = pulses
    norm_sq = energy_pairing(one, one, period)
    assert norm_sq > 0 and energy_pairing(other, other, period) == norm_sq
    assert energy_pairing(one, other, period) == 0
    print(f"Two exact divergence-free pulses: energy {norm_sq}, cross pairing 0.")


def check_thermal_wavepacket():
    # A transverse planar wave lets the support cut be checked in one axis.
    # The other axes use momentum 0,0 and pi/N, so this is a slice of the
    # actual four-dimensional free Wilson symbol.
    period = 128
    width = 5
    direction_coordinates = np.arange(period)
    frequencies = 2 * pi * np.fft.fftfreq(period)
    profiles = np.exp(2j * pi * np.outer(np.arange(width), direction_coordinates) / period)
    fejer = np.abs(profiles.sum(axis=0)) ** 2 / width
    fejer /= np.linalg.norm(fejer)
    gauge = np.cos(2 * pi * direction_coordinates / period)
    time_momentum = pi / period
    low_radius = 2 * pi * (width + 0.5) / period
    high = np.hypot(frequencies, time_momentum) > low_radius
    # A_1(x_2) is divergence-free, and v has p_1=0, so W1(A)v=0.
    # The spin-color skew vertex acts with unit norm on the chosen directions.
    kinetic = np.fft.fft(gauge * fejer, norm="ortho")
    np.testing.assert_allclose(kinetic[high], 0, atol=3e-14)
    tadpole = np.linalg.norm(gauge * fejer) ** 2 / 2
    assert 0.43 < tadpole < 0.5
    print(f"Thermal planar witness: zero high leakage, k_v={tadpole:.9f}.")


def check_independent_maximum():
    count = 100_000
    low = sqrt(log(count))
    high = 3 * low
    below = exp(count * log1p(-erfc(low / sqrt(2))))
    above = count * erfc(high / sqrt(2))
    assert below < 1e-10 and above < 1e-12
    print(f"Independent Gaussian maximum: failure probability ≤ {below + above:.3g}.")


if __name__ == "__main__":
    check_exact_pulses()
    check_thermal_wavepacket()
    check_independent_maximum()
