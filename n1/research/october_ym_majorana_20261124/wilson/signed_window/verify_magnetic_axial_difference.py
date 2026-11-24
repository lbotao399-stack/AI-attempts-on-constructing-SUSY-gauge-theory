"""Evaluate the axis axial projection at its magnetic root without root subtraction."""
from fractions import Fraction
from math import factorial

import numpy as np
from numpy.polynomial.legendre import leggauss


def pole_data(radius, order):
    nodes, weights = leggauss(order)
    end = np.pi*radius
    bounds = [x for x in (0,.1,.5,2,6,14,30,60) if x < end]+[end]
    k = np.concatenate([((a+b)+(b-a)*nodes)/(2*radius) for a,b in zip(bounds,bounds[1:])])
    weight = np.concatenate([(b-a)*weights/2 for a,b in zip(bounds,bounds[1:])])
    h = 4*np.sin(k/2)**2
    w = (h[:,None,None]+h[None,:,None]+h[None,None,:])/2
    fourth = (h[:,None,None]**2+h[None,:,None]**2+h[None,None,:]**2)/4
    sine = 2*w-fourth
    measure = weight[:,None,None]*weight[None,:,None]*weight[None,None,:]

    def evaluated(m):
        occupation = 1+w+m
        energy = 2*np.arcsinh(np.sqrt(((w+m)**2+sine)/(4*occupation)))
        pole = (w*w+fourth-m*m)/(2*occupation)
        v = np.exp(-radius*energy)*measure/(2*occupation)
        h = v/np.sinh(energy)
        mplus = m+pole
        s, v0, square = (mplus*h).sum(), v.sum(), (mplus*mplus*h).sum()
        return (mplus*v).sum()/v0, s*square/(s*s+v0*v0)
    return evaluated


def check(radius, order):
    kernels = pole_data(radius, order)
    m = -72/radius**4
    for _ in range(7):
        magnetic, _ = kernels(m)
        m -= magnetic
    magnetic, axial = kernels(m)
    assert abs(magnetic*radius**4) < 1e-12
    return m*radius**4, -axial*radius**10


def main():
    nu = -72
    one = Fraction(nu+24,4)
    two = (nu**2+48*nu+factorial(9)*Fraction(17,420))/4
    assert (one,two,-4*one*two) == (-12,4104,196992)
    for r in (32,64,128,256):
        _, low = check(r,13)
        m, high = check(r,15)
        print(f'R={r:3}  R^4 magnetic root={m:.9f}   -R^10 axial ratio={high:.4f}   quadrature change={abs(low-high):.4g}')
        assert abs(low-high) < 0.1
    assert abs(high/196992-1)<.01


if __name__ == '__main__':
    main()
