"""Certify the infinite-volume unit-pin Wilson mean by its finite residual.

The FFT only chooses an integer candidate. The residual and the row
bound on that candidate are checked exactly.
"""

from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

def generate(directory, N, L):
    SCALE = 10**14
    masks = [0, 1, 2, 4, 8] + [2**i+2**j for i in range(4) for j in range(i+1, 4)]
    P = np.stack(np.meshgrid(*([2*np.pi*np.fft.fftfreq(N)]*4), indexing="ij"), axis=-1).reshape(-1, 4)
    n = len(P)
    body = np.ones(n)
    vec = np.zeros((n, 4))
    left = np.zeros((5, n, 5), dtype=complex)
    for alias in product(range(-1, 2), repeat=4):
        q = (P + 2*np.pi*np.array(alias))/3
        cos, sin = np.cos(q), np.sin(q)
        f = np.prod((1+2*cos)/3, axis=1)
        w = np.sum(1-cos, axis=1)
        den = w*w + np.sum(sin*sin, axis=1)
        den[den == 0] = 1
        red = f/den
        body += w*f*red
        vec += (f*red)[:, None]*sin
        phases = np.ones(n, dtype=complex)
        terms = np.concatenate([w[:,None], sin], axis=1)
        for j in range(5):
            left[j] += (phases*red)[:, None]*terms
            if j < 4:
                phases *= np.exp(1j*q[:, j])

    den = 9*(body*body + np.sum(vec*vec, axis=1))
    indices = np.arange(-L, L+1) % N
    for j in range(5):
        scalar, vector = left[j, :, 0], left[j, :, 1:]
        values = [(scalar*body + np.sum(vector*vec, axis=1))/den]
        values.extend((1j*(scalar*vec[:,i]-body*vector[:,i]))/den for i in range(4))
        values.extend((vector[:,i]*vec[:,k]-vector[:,k]*vec[:,i])/den
                      for i in range(4) for k in range(i+1,4))
        out = np.zeros((2*L+1,)*4+(16,), dtype=np.int64)
        for mask, value in zip(masks, values):
            value[0] = 1/9 if mask == 0 else 0
            coeff = np.fft.ifftn(value.reshape((N,)*4))[np.ix_(*([indices]*4))]
            assert abs(coeff.imag).max() < 1e-12
            out[...,mask] = np.rint(coeff.real*SCALE).astype(np.int64)
        np.save(directory/f"b{N}_{L}_{j}.npy", out)


def certify(directory, N, L):
    BASE = 10**14
    t = Fraction(10, 9)
    cosh_s = (t+1/t)/2
    sinh_s = (t-1/t)/2
    b1 = (1+t+1/t)/3
    b2 = (1+t*t+1/(t*t))/3
    pin_square = b2**8/2 - 2*b1**8 + Fraction(3, 2)
    assert pin_square < Fraction(51, 1000)**2
    gap = Fraction(1, 2)-4*(cosh_s-1)-2*sinh_s-Fraction(51, 1000)
    assert gap == Fraction(647, 3000)
    assert 2*(cosh_s/sinh_s)**2/gap < 850

    representatives = [
        np.pad(np.load(directory / f"b{N}_{L}_{j}.npy"),
               [(1, 1)] * 4 + [(0, 0)])
        for j in range(5)
    ]
    assert all(candidate.dtype == np.int64 for candidate in representatives)
    assert all(np.all((-BASE < a) & (a < BASE)) for a in representatives)
    MAX = max(int(np.abs(candidate).max()) for candidate in representatives)
    assert MAX < BASE and 5000*MAX+18*BASE < 2**62


    def reorder(coordinates):
        axes = [i for i, v in enumerate(coordinates) if v]
        return axes + [i for i, v in enumerate(coordinates) if not v]


    def signed_clifford_permutation(mask, axes, signs):
        image = [axes[i] for i in range(4) if mask & (1 << i)]
        inversions = sum(x > y for i, x in enumerate(image) for y in image[i+1:])
        sign = (-1)**inversions
        for axis in image:
            sign *= signs[axis]
        return sum(1 << axis for axis in image), sign


    def get_row(offset):
        nonzero = sum(v != 0 for v in offset)
        axes = reorder(offset)
        array_axes = [axes.index(j) for j in range(4)]
        signs = [x if x else 1 for x in offset]
        array = representatives[nonzero].transpose((*array_axes,4))
        slices = tuple(slice(None,None,sign) for sign in signs)
        array = array[slices]
        result = np.empty_like(array)
        for mask in range(16):
            target, sign = signed_clifford_permutation(mask, axes, signs)
            result[...,target] = sign*array[...,mask]
        return result


    def neighbor_row(offset, direction, step):
        shifted = list(offset)
        shifted[direction] += step
        if abs(shifted[direction]) <= 1:
            return get_row(shifted)
        shifted[direction] -= step * 3
        return np.roll(get_row(shifted), -step, axis=direction)


    def gamma_left(array, direction):
        result = np.empty_like(array)
        for mask in range(16):
            swaps = (mask & ((1<<direction)-1)).bit_count()
            result[...,mask^(1<<direction)] = (-1)**swaps*array[...,mask]
        return result


    def exact_sum(array):
        values = array.reshape(-1)
        assert int(values.max())*min(len(values), 10000) < 2**63
        return sum(int(values[j:j+10000].sum(dtype=np.int64))
                   for j in range(0,len(values),10000))


    def gamma_tables():
        zero = np.zeros((2,2),dtype=np.int64)
        identity = np.eye(2,dtype=np.int64)
        sigma_one = np.array([[0,1],[1,0]],dtype=np.int64)
        sigma_three = np.diag(np.array([1,-1],dtype=np.int64))
        antisymmetric = np.array([[0,-1],[1,0]],dtype=np.int64)
        real_top = [identity,zero,antisymmetric,zero]
        imag_top = [zero,-sigma_one,zero,-sigma_three]
        real_gamma = [np.block([[zero,x],[x.T,zero]]) for x in real_top]
        imag_gamma = [np.block([[zero,x],[-x.T,zero]]) for x in imag_top]
        real_basis, imag_basis = [], []
        for mask in range(16):
            real = np.eye(4,dtype=np.int64)
            imag = np.zeros((4,4),dtype=np.int64)
            for j in range(4):
                if mask & (1<<j):
                    real, imag = (real@real_gamma[j]-imag@imag_gamma[j],
                                  real@imag_gamma[j]+imag@real_gamma[j])
            real_basis.append(real)
            imag_basis.append(imag)
        return np.array(real_basis), np.array(imag_basis)


    REAL, IMAG = gamma_tables()


    def block_majorant(array):
        # Round complex integer entries toward zero to a 10^-9 grid.
        # Each 4 by 4 spin matrix loses operator norm at most 8*10^-9.
        real = np.einsum("...g,gst->...st",array,REAL)
        imag = np.einsum("...g,gst->...st",array,IMAG)
        unit = 10**9
        denominator = BASE//unit
        active_sites = np.count_nonzero(np.any(array,axis=-1))
        real = np.sign(real)*(np.abs(real)//denominator)
        imag = np.sign(imag)*(np.abs(imag)//denominator)
        bound = max(int(np.abs(real).max()), int(np.abs(imag).max()))
        assert 64*bound**2 < 2**62
        gram_real = (np.einsum("...ki,...kj->...ij",real,real)
                     +np.einsum("...ki,...kj->...ij",imag,imag))
        gram_imag = (np.einsum("...ki,...kj->...ij",real,imag)
                     -np.einsum("...ki,...kj->...ij",imag,real))
        norm_sq = (np.abs(gram_real)+np.abs(gram_imag)).sum(axis=-1).max(axis=-1)
        roots = sum(isqrt(int(value))+1 for value in norm_sq.reshape(-1) if value)
        return Fraction(roots+8*int(active_sites),unit)


    average = np.zeros_like(representatives[0])
    for s in product((-1,0,1), repeat=4):
        average += get_row(s)

    max_mean = max(block_majorant(row) for row in representatives)
    max_residual = Fraction(0)
    for offset in product((-1,0,1), repeat=4):
        row = get_row(offset)
        res = 648*row + 2*average
        for direction in range(4):
            u = neighbor_row(offset,direction,1)
            v = neighbor_row(offset,direction,-1)
            res -= 81*(u-gamma_left(u,direction)+v+gamma_left(v,direction))
        res[(L+1,)*4+(0,)] -= 18*BASE
        residual = Fraction(exact_sum(np.abs(res)),162*BASE)
        max_residual = max(max_residual,residual)

    assert max_mean < Fraction(43,100), max_mean
    assert max_residual < Fraction(1,10**6), max_residual
    upper = Fraction(1733,1000)*(max_mean+850*max_residual)
    assert Fraction(1733,1000)**2 > 3
    assert upper < Fraction(3,4), upper
    print("Exact integer mean bound:",max_mean)
    print("Exact integer residual bound:",max_residual)
    print("Oriented physical mean certified upper:",upper)


def main():
    period = 20
    coarse_radius = 9
    with TemporaryDirectory(prefix="wilson_unit_pin_") as path:
        directory = Path(path)
        generate(directory, period, coarse_radius)
        certify(directory, period, coarse_radius)


if __name__ == "__main__":
    main()
