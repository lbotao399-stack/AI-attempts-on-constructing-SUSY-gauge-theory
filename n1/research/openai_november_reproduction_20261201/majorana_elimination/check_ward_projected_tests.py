"""Exact finite-bank tests using reciprocity, clock diagonals and two-clock squares."""
from fractions import Fraction
from itertools import product
from math import ceil, floor

from sympy import Matrix

from check_ward_neighbor_squares import square_coefficients
from check_ward_thermal_planes import field_means


def clock_square(lag, spin, u, v):
    direction = {'E': u, 'B': v}
    return {(lag,spin,i,j): direction[i]*direction[j] for i,j in product('EB',repeat=2)}


def interval(field, coefficients):
    lift = Fraction(1,10**17)
    radius = lift*sum(map(abs,coefficients.values()))
    return tuple(sum(c*field[key][end if c>=0 else 1-end] for key,c in coefficients.items())
                 + (2*end-1)*radius for end in (0,1))


def distance_bounds(fields, tests, equalities=0, *, componentwise=False):
    intervals = [[interval(field, form) for form in tests] for field in fields]
    center = Matrix([[10**12*(lo+hi)/2 for lo,hi in row] for row in intervals])
    radius = Matrix([[10**12*(hi-lo)/2 for lo,hi in row] for row in intervals])
    inverse = center.inv()
    price = -inverse*Matrix.ones(8,1)
    variation = inverse.applyfunc(abs)*radius
    first = variation*price.applyfunc(abs)
    if componentwise:
        majorant = (Matrix.eye(8)-variation).inv()
        assert min(majorant) >= 0
        error = majorant * first
    else:
        eta = max(sum(variation.row(i)) for i in range(8))
        assert eta<1
        error = first + variation*Matrix.ones(8,1)*max(first)/(1-eta)
    assert all(abs(p)>e for p,e in zip(price,error,strict=True))
    assert all(price[i]>error[i] for i in range(equalities,8))
    norms = [sum(map(abs,form.values())) for form in tests]
    norm = sum(n*abs(p) for n,p in zip(norms,price,strict=True))
    uncertainty = sum(n*e for n,e in zip(norms,error,strict=True))
    return floor(1/(norm+uncertainty)),ceil(1/(norm-uncertainty))


def symmetry_and_diagonals(diagonal_entries):
    tests = [{(lag,spin,'E','B'):1,(lag,spin,'B','E'):-1}
             for spin in (1,-1) for lag in (-1,0,1)]
    tests.extend({(lag,spin,plane,plane):1} for lag,spin,plane in diagonal_entries)
    return tests


def complete_orbit_tests(symmetric):
    if not symmetric:
        return symmetry_and_diagonals([(0,-1,'E'),(1,-1,'E')])
    tests = [clock_square(0,1,3,-1),clock_square(0,1,5,-1),clock_square(0,-1,1,-2)]
    tests.extend(square_coefficients(spin,vector) for spin,vector in (
        (-1,(0,5,0,-3)),(-1,(1,5,0,-4)),(1,(1,-4,1,6)),
        (1,(1,-3,0,5)),(1,(1,-3,1,6))))
    return tests


def separate_clock_floor(fields, weights):
    assert sum(weights)==1
    def mixture(form):
        boxes = [interval(field, form) for field in fields]
        return tuple(sum(w*b[end if w>=0 else 1-end] for w,b in zip(weights,boxes,strict=True))
                     for end in (0,1))
    floors = []
    for lag,spin in product((-1,0,1),(-1,1)):
        e,b = [mixture({(lag,spin,i,i):1}) for i in 'EB']
        mixed = mixture({(lag,spin,'E','B'):Fraction(1,2),(lag,spin,'B','E'):Fraction(1,2)})
        assert min(e[0],b[0])>0
        det = e[0]*b[0]-max(map(abs,mixed))**2
        assert det>0
        floors.append(floor(10**12*det/(e[1]+b[1])))
    return min(floors)


def main():
    fields = field_means()
    assert distance_bounds(fields,symmetry_and_diagonals([(-1,-1,'E'),(0,-1,'E')]),6) == (18442,18475)
    weights = [Fraction(v,2) for v in (0,0,0,-1,0,1,2,0)]
    assert separate_clock_floor(fields,weights) == 28379
    forms = [clock_square(lag,spin,u,v) for lag,spin,u,v in (
        (0,1,7,-5),(1,1,7,-2),(0,-1,8,5),(1,-1,0,1),(1,-1,1,-8))]
    forms.extend(square_coefficients(spin,vector) for spin,vector in (
        (-1,(0,4,1,-5)),(-1,(0,6,1,-5)),(-1,(1,-6,-1,3))))
    assert distance_bounds(fields,forms) == (10143,10291)
    print('Four origins: symmetry and two diagonals [18442,18475], independent-clock floor 28379, two-clock lower bound 10143, in units of 1e-12.')

    fields = field_means(complete=True)
    assert distance_bounds(fields,complete_orbit_tests(False),6) == (374,395)
    assert distance_bounds(fields,complete_orbit_tests(True)) == (1370,1430)
    assert separate_clock_floor(fields,[0,0,0,0,0,1,1,-1]) == 1137
    print('All 36 origins: symmetry and two diagonals [374,395], independent-clock floor 1137, two-clock lower bound 1370, in units of 1e-12.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
