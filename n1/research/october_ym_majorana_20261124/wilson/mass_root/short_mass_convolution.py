"""Finite four-dimensional convolution form of the unpinned short-path coefficient."""

from itertools import combinations

import numpy as np


def evaluate(period):
    axes = np.ogrid[tuple(slice(period) for _ in range(4))]
    thermal = [2*np.pi*(axis + (0.5 if j == 0 else 0))/period for j, axis in enumerate(axes)]
    sine = [np.sin(axis) for axis in thermal]
    cosine = [np.cos(axis) for axis in thermal]
    wilson = sum(1-v for v in cosine)
    d = wilson**2 + sum(v*v for v in sine)
    b = np.mean(sum(v*v for v in sine) / d)
    gauge = sum(4*np.sin(np.pi*axis/period)**2 for axis in axes)
    gauge.flat[0] = 1
    kernel = 1/gauge
    kernel.flat[0] = 0
    volume = period**4
    transformed = np.fft.rfftn(kernel) / volume

    def bilinear(f, h):
        convolution = np.fft.irfftn(transformed * np.fft.rfftn(h/d), s=d.shape, axes=(0, 1, 2, 3))
        return np.mean((f/d)*convolution)

    ordinary = 0.
    for i, j, multiplicity in ((0, 1, 3), (1, 0, 3), (1, 2, 6)):
        a, c, v = sine[i], cosine[i], sine[j]
        for f, h in ((a*a, c), (a*c, a)):
            ordinary += multiplicity*(bilinear(f*v, h*v)-bilinear(f, h*v*v))
        for f, h in ((1, wilson), (c, c*wilson), (-a, a*wilson)):
            ordinary += multiplicity*(bilinear(f*v*v, h)-bilinear(f*v, h*v))
    # Harmonic curvature has covariance I/3 on the six planes per color.
    constant = 0.
    for i, j in combinations(range(4), 2):
        ci, cj = cosine[i], cosine[j]
        t = -wilson*ci*ci*cj*cj+ci*ci*cj*sine[j]**2+cj*cj*ci*sine[i]**2
        constant += np.mean(t/(d*d))
    return b, -2*ordinary/b, 2*constant/(3*volume*b)


if __name__ == '__main__':
    from pathlib import Path
    from runpy import run_path
    coefficient = run_path(str(Path(__file__).with_name('verify_unpinned_mass_coefficient.py')))['coefficient']

    den, regular, harmonic = coefficient()
    b, nonzero, constant = evaluate(3)
    np.testing.assert_allclose([b, nonzero, constant],
                               [float(den)/81, float(regular), float(harmonic)], rtol=1e-12)
    for n in (3, 4, 6, 8, 12, 16):
        b, nonzero, constant = evaluate(n)
        print(n, b, nonzero, constant, nonzero + constant, constant*n**4)
