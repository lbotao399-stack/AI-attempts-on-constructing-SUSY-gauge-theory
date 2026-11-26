"""Exact Wilson-weight truncation and a six-staple SU(2) Haar replay at beta=8."""
from fractions import Fraction as F
from math import factorial


def relative_error(beta, degree, plaquettes):
    t = 2*F(beta)
    if not 0 <= t < degree+2:
        raise ValueError("The first omitted Taylor ratio must be smaller than one")
    partial = sum(t**j/factorial(j) for j in range(degree+1))
    first = t**(degree+1)/factorial(degree+1)
    individual = first / ((1-t/(degree+2))*partial)
    total = plaquettes*individual
    if total >= 1:
        raise ValueError("Increase the polynomial degree for the full lattice")
    return total/(1-total)


def convolve(a,b):
    result = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j] += x*y
    return result


def six_staples(degree):
    # y=(1+Re U)/2 has the Beta(3/2,3/2) law under normalized SU(2) Haar.
    one = [F(16**j,factorial(j)) for j in range(degree+1)]
    square = convolve(one,one)
    cube = convolve(one,square)
    coeffs = convolve(cube,cube)
    moments = [F(1)]
    for j in range(len(coeffs)+1):
        moments.append(moments[-1]*F(2*j+3,2*j+6))
    mass = sum(c*m for c,m in zip(coeffs,moments))
    price = sum(2*c*(moments[j]-moments[j+1]) for j,c in enumerate(coeffs))/mass
    color = sum(4*c*(moments[j+1]-moments[j+2]) for j,c in enumerate(coeffs))/mass
    return price, color


def bessel(n, z, stop=96):
    term = (z/2)**n/factorial(n)
    total = term
    for j in range(1,stop+1):
        term *= z*z/(4*j*(j+n))
        total += term
    ratio = z*z/(4*(stop+1)*(stop+1+n))
    assert 0 < ratio < 1
    return total, total+term*ratio/(1-ratio)


if __name__ == "__main__":
    for degree, bits in ((48,21),(64,50),(80,86),(96,125)):
        error = relative_error(8,degree,12*6**4)
        assert error < F(1,2**bits)
        print(f"6^4, two fields, J={degree}: full relative weight excess < 2^-{bits}")
    degree = 64
    error = relative_error(8,degree,6)
    price,color = six_staples(degree)
    lo1,hi1 = bessel(1,F(48))
    lo2,hi2 = bessel(2,F(48))
    ratio_lo,ratio_hi = lo2/hi1,hi2/lo1
    # Positive observable expectations in the original law lie within
    # a factor 1+error of the normalized polynomial Haar evaluation.
    for calc,lower,upper in ((price,1-ratio_hi,1-ratio_lo),
                             (color,ratio_lo/16,ratio_hi/16)):
        assert calc/(1+error) <= lower <= upper <= calc*(1+error)
        scale=10**14
        unit=int(lower*scale)
        assert unit < lower*scale <= upper*scale < unit+1
        print(f"Original one-link conditional moment lies in ({unit},{unit+1})/10^14")
