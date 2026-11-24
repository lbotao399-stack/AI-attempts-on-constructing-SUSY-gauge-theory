"""Free Wilson axial ratio on coordinate diagonals, integrating one momentum exactly."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def check_coordinate_differences(direction):
    """Taylor jets of scalar Newton and biharmonic kernels, in units pi^-2."""
    distance_squared = sum(direction)
    zero = (0,)*4
    steps = {tuple(int(i == axis)*(degree) for i in range(4)):
             (2*direction[axis] if degree == 1 else 1)
             for axis in range(4) for degree in (1,2)}
    power = {zero:1}
    newton, biharmonic = defaultdict(Fraction), defaultdict(Fraction)
    for j in range(10):
        n_coeff = Fraction((-1)**j,4*distance_squared**(j+1))
        log_coeff = Fraction((-1)**j, 16*j*distance_squared**j) if j else 0
        for key, value in power.items():
            factor = prod(factorial(i) for i in key)
            newton[key] += n_coeff*value*factor
            biharmonic[key] += log_coeff*value*factor
        next_power = defaultdict(int)
        for first, value in power.items():
            for step, multiplier in steps.items():
                index = tuple(x+y for x,y in zip(first,step))
                if sum(index)<=9 and multiplier:
                    next_power[index] += value*multiplier
        power = next_power

    def indices(word):
        return tuple(word.count(i) for i in range(4))

    def h0(*word):
        return newton[indices(word)]

    def h2(*word):
        return sum(biharmonic[indices(word+(i,)*4)] for i in range(4))/3

    def w6(*word):
        return -sum(h0(*word,i,i,j,j) for i,j in combinations(range(4),2))/4

    def w8(*word):
        return -sum(h2(*word,i,i,j,j)+(h0(*word,i,i,i,i,j,j)+h0(*word,i,i,j,j,j,j))/12
                    for i,j in combinations(range(4),2))/4

    leading = w6(0)/h0(0)
    if leading:
        return leading
    return (w8(0)+w6(0,0,0)/6)/h0(0)


def scaled_nodes(radius, order):
    end = np.pi * radius
    limits = [0, 0.08, 0.4, 1.5, 4, 8, 14, 22, 32, 45, 62, 85]
    limits = [limit for limit in limits if limit < end] + [end]
    nodes, weights = leggauss(order)
    momenta = np.concatenate([((a+b)+(b-a)*nodes)/(2*radius) for a,b in zip(limits,limits[1:])])
    weight = np.concatenate([(b-a)*weights/2 for a,b in zip(limits,limits[1:])])
    return momenta, weight


def diagonal_ratio(radius, order, masses):
    # The first momentum is integrated analytically. Stream the second to bound memory.
    # Cube reflections leave one transverse cosine for each other shifted coordinate.
    k, weight = scaled_nodes(radius, order)
    squared = 4*np.sin(k/2)**2
    oscillation = np.cos(radius*k)
    two_weights = weight[:,None]*weight[None,:]
    last_sum = squared[:,None]+squared[None,:]
    last_fourth = squared[:,None]**2+squared[None,:]**2
    accum = {m: np.zeros((3,4)) for m in masses}
    for first, measure, cosine in zip(squared, weight, oscillation):
        w = (first+last_sum)/2
        fourth = (first**2+last_fourth)/4
        sine = 2*w-fourth
        factors = [measure*two_weights, measure*cosine*two_weights,
                   measure*cosine*two_weights*oscillation[:,None]]
        for mass in masses:
            occupation = 1+w+mass
            energy = 2*np.arcsinh(np.sqrt(((w+mass)**2+sine)/(4*occupation)))
            wilson_at_pole = (w*w+fourth-mass**2)/(2*occupation)
            vector = np.exp(-radius*energy)/(2*occupation)
            scalar = (wilson_at_pole+mass)*vector/np.sinh(energy)
            parts = (scalar,vector,scalar*wilson_at_pole,vector*wilson_at_pole)
            for direction, factor in enumerate(factors):
                accum[mass][direction] += [(part*factor).sum() for part in parts]
    result = {}
    for mass, table in accum.items():
        scalar, vector, ws, wv = table.T
        # All nonzero-direction vector components are equal by permutation symmetry.
        counts = np.arange(1,4)
        result[mass] = mass+(scalar*ws+counts*vector*wv)/(scalar**2+counts*vector**2)
    return result


def main():
    exact = [check_coordinate_differences((1,)*j+(0,)*(4-j)) for j in (1,2,3)]
    assert exact == [72,306,Fraction(-8,3)]
    print('Exact coordinate-difference coefficients:', *exact, flush=True)
    for radius in (32,64,128,256):
        scales = np.array([radius**4, radius**6, radius**4])
        targets = np.array([-72.,-306.,8./3])
        left = (targets-np.array([7.,40.,0.6]))/scales
        right = (targets+np.array([7.,40.,0.6]))/scales
        masses = [0., *left, *right]
        high = diagonal_ratio(radius, 14, masses)
        coarse = diagonal_ratio(radius, 11, [0.])
        shift = scales*high[0.]
        numerical_change = np.abs(shift-scales*coarse[0.])
        print(f'R={radius:3}   scaled ratios(0)={shift}    quadrature changes={numerical_change}', flush=True)
        assert np.max(numerical_change) < .01
        for j in range(3):
            assert high[left[j]][j] < 0 < high[right[j]][j]
        if radius == 256:
            assert np.max(np.abs(shift+targets)) < 1.


if __name__ == '__main__':
    main()
