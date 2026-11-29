"""Exact compact clover spin traces and temporal Green functions at finite periods."""

from fractions import Fraction as F
from itertools import combinations

import sympy as sp


def green_column(cosh_energy, period, seam):
    """Invert 2 cosh(omega) minus the two time shifts on a unit time source."""
    # J_0=x and J_1=cosh(omega)x-1/2 solve the source equation.
    affine = [(F(1), F(0)), (cosh_energy, F(-1, 2))]
    for _ in range(2, period + 1):
        affine.append(tuple(2*cosh_energy*last - prior
                            for last, prior in zip(affine[-1], affine[-2])))
    slope, intercept = affine[-1]
    initial = -intercept/(slope - seam)
    values = [slope*initial + intercept for slope, intercept in affine[:-1]]
    for t, value in enumerate(values):
        left = values[t-1] if t else seam*values[-1]
        right = values[t+1] if t+1 < period else seam*values[0]
        assert 2*cosh_energy*value - left - right == int(t == 0)
    return values


def check_mode(period, squared_waves, mass):
    waves = tuple(map(F, squared_waves))
    half = [1 - wave/4 for wave in waves]
    total = sum(waves)
    time = period//3
    boson = green_column(1+total/2, period, 1)
    b = 1 + mass + total/2
    sine_squared = sum(wave*h for wave, h in zip(waves, half))
    fermion = green_column((b*b+1+sine_squared)/(2*b), period, -1)
    half_time = [(2*boson[t] + boson[t-1] + boson[(t+1) % period])/4 for t in range(period)]
    wave_time = [2*half_time[t] - half_time[t-1] - half_time[(t+1) % period] for t in range(period)]
    coefficient = sum(wave*(wave+total)*(sum(half)-h)/4 for wave, h in zip(waves, half))
    products = []
    for t in (time-1, time+1):
        electric = sum(h*(wave_time[t]+wave*half_time[t]) for wave,h in zip(waves,half))
        magnetic = sum(half[i]*half[j]*(waves[i]+waves[j])*boson[t] for i,j in combinations(range(3),2))
        assert -electric-magnetic == coefficient*boson[t]
        temporal_spin = (fermion[t-1] - fermion[t+1])/(2*b)
        products.append(12*(-electric-magnetic)*temporal_spin/period**3)
    assert coefficient >= 0 and (products[0] > products[1]) == (coefficient > 0)


def check_spin():
    pauli = [sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-sp.I],[sp.I,0]]), sp.diag(1,-1)]
    gamma = [sp.diag(1,1,-1,-1)]
    for p in pauli:
        gamma.append(sp.BlockMatrix([[sp.zeros(2), sp.I*p],[-sp.I*p, sp.zeros(2)]]).as_explicit())
    for planes, sign in [([(0,i) for i in range(1,4)],-1),(list(combinations(range(1,4),2)),1)]:
        for i,j in planes:
            for k,l in planes:
                for spin, component in enumerate([sp.eye(4), *gamma]):
                    trace = -sp.trace(gamma[0]*gamma[i]*gamma[j]*component*gamma[k]*gamma[l])
                    assert trace == sign*4*int(spin == 1 and (i,j) == (k,l))


if __name__ == '__main__':
    check_spin()
    for n, waves in [(12,(3,2,0)),(12,(4,4,4)),(39,(3,0,0)),(42,(4,3,0))]:
        for m in [F(-1,2592), F(0), F(1,2592)]:
            check_mode(n,waves,m)
            b = 1+m
            g = green_column((b*b+1)/(2*b),n,-1)
            spin = [(g[t-1]-g[t+1])/(2*b) for t in (n//3-1,n//3+1)]
            assert (spin[0] > spin[1]) == (m != 0)
    assert F(4*256,45*2**15) > F(1,2**11)
    print('Compact spin traces, 12 signed-mass nonzero momentum cases, zero modes, and the axial lower constant passed.')
