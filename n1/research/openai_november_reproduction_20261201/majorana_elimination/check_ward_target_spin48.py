"""Native spin positivity on the two-origin, target-coupling period-48 descendants."""
from fractions import Fraction as F
from itertools import product

from sympy import Matrix

from check_heavy_ward_reflection import readings
from check_rhmc_ward_first_batches import mean
from check_ward_matched_large_clocks import certified_planes, decimal_bounds, determinant, packet_pins
from check_ward_matched_parent_orbit import pinned
from check_ward_parent_and_chains48 import lift_defect, raw_rows
from check_ward_target_trajectories48 import target_rows


def linear_form(terms):
    return tuple(sum(c*box[end if c >= 0 else 1-end] for c, box in terms) for end in (0,1))


def three_forms(field):
    def quadratic(spin, clock, electric, magnetic, curvature=False):
        clover = {'E':electric, 'B':magnetic}
        coefficients = (1,-2,1) if curvature else (1,)
        norm = (abs(electric)+abs(magnetic))**2 * sum(map(abs, coefficients))
        terms = [(F(c*clover[x]*clover[y], norm), field[clock+r-16,spin,x,y])
                 for r,c in enumerate(coefficients) for x,y in product('EB', repeat=2)]
        return linear_form(terms)
    return (quadratic(1,17,1,0), quadratic(1,15,1,0,True), quadratic(1,15,2,-1,True))


def price(fields):
    center = Matrix(3, 3, lambda i,k: 10**9*sum(fields[i][k])/2)
    radius = Matrix(3, 3, lambda i,k: 10**9*(fields[i][k][1]-fields[i][k][0])/2)
    inverse = center.inv()
    variation = inverse.applyfunc(abs)*radius
    assert max(sum(variation.col(i)) for i in range(3)) < F(1716,10**6)
    coefficients = -inverse*Matrix.ones(3,1)
    error = (Matrix.eye(3)-variation).inv()*variation*coefficients.applyfunc(abs)
    assert min(error) >= 0 and min(coefficients-error) > 0
    bounds = [decimal_bounds((c-e,c+e),10**6) for c,e in zip(coefficients,error,strict=True)]
    assert bounds == [(2154,2190),(11074,11256),(129719,129981)]
    assert 1000/sum(coefficients+error) > 6972


def replay():
    earlier = pinned('ward_matched_clocks48.json.xz',packet_pins[48])
    packet = pinned('ward_target_trajectories48.json.xz',
                    'f8b2752b6c1c78a6de0f1570422322f59e3a7f54c6769e95423f5b084388985f')
    fields, direct = [], []
    for i,job in zip((0,1,3),(6147758,6147759,6147760),strict=True):
        name = f'b08-correct04-48-{i}-minus'
        parent = raw_rows(earlier['runs'][f'b08-queue04-48-{i}-minus'])[0]['input_sha256']
        target_rows(packet,i,-1,parent,job)
        header, settings, child, move, scan, *origins = raw_rows(packet['runs'][name])
        defect = lift_defect(scan['lift'],child['sha256'],48,F(1,100000))
        allowance = 4*36*105*defect
        planes = [certified_planes(r['ward'],F(-1,2592),range(-16,32)) for r in origins]
        stencil = {}
        for j,spin,x,y in product((15,16,17),(-1,1),'EB','EB'):
            key = j-16,spin,x,y
            reversed_key = 48-j-16,-spin,y,x
            lo,hi = mean([p[k][0] for p in planes for k in (key,reversed_key)])
            stencil[key] = lo-allowance, hi+allowance
        fields.append(three_forms(stencil))
        direct.append(readings({k:(v,None) for k,v in stencil.items()})[-1])
    for distinct,expected in ((True,((180482,180709),(-15629,-15373))),
                              (False,((169626,169854),(182180,182436)))):
        ix = [(i,k) for i,k in product(range(3),repeat=2) if i!=k or not distinct]
        results = tuple(decimal_bounds(mean([determinant(direct[i][r],direct[k][r+1])
                                            for i,k in ix]),10**18) for r in (1,0))
        assert results == expected
    boxes = [decimal_bounds(row[2],10**12) for row in fields]
    assert boxes == [(-6521,-6506),(-8197,-8181),(-9536,-9521)]
    assert max(row[2][1] for row in fields) < -F(6506,10**12)
    price(fields)
    print('Negative-mass target descendants, projected positive-spin entry discrepancy > 6972/10^12')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    replay()
