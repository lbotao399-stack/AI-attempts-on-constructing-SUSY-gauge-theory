"""Verify the SU(2) folding multipliers and finite Ward margins with exact arithmetic."""

from fractions import Fraction as F
from itertools import product
from math import comb

import sympy as sp


def check_class_fold():
    x = sp.symbols('x')
    for frequency in (2, 3, 8, 24):
        for mode in (1, 2, 3):
            k = 2*frequency*mode
            assert sp.expand(2*sp.chebyshevt(k,x)-sp.chebyshevu(k,x)+sp.chebyshevu(k-2,x)) == 0
    # Direct Haar polynomial moments for a translated central density.
    # w(u) = const*(1+u_0)^8 and Q is a unit quaternion with first component c.
    # Given the measured first component x, the remaining angular coordinate
    # in the prediction direction is uniform on [-1,1] on the two-sphere.
    def haar(poly):
        total = 0
        for (k,), value in sp.Poly(poly,x).terms():
            if k%2 == 0:
                j = k//2
                total += value*sp.Rational(comb(2*j,j),4**j*(j+1))
        return total
    base = (1+x)**8
    normalizer = haar(base)
    for c in (sp.Rational(1), sp.Rational(-2,3), sp.Rational(3,5)):
        shifted = sum(sp.Rational(comb(8,2*j),2*j+1)*(1+c*x)**(8-2*j)
                      *((1-c*c)*(1-x*x))**j for j in range(5))
        assert haar(shifted) == normalizer
        for k in (4,6,8,10):
            def multiplier(d):
                return haar(base*sp.chebyshevu(d-1,x))*sp.chebyshevu(d-1,c)/d
            assert haar(2*sp.chebyshevt(k,x)*shifted) == multiplier(k+1)-multiplier(k-1)


def check_local_edges():
    for side in (3,4,5):
        origin = (0,0,0,0)
        def incident(site):
            edges = set()
            for axis in range(4):
                back = list(site)
                back[axis] = (back[axis]-1)%side
                edges.update(((site,axis),(tuple(back),axis)))
            return edges
        def other(site, edge):
            start,axis = edge
            end = list(start)
            end[axis] = (end[axis]+1)%side
            return tuple(end) if site==start else start
        center = (origin,0)
        end = other(origin,center)
        u_edges, v_edges = incident(origin)-{center}, incident(end)-{center}
        groups = [{center},u_edges,v_edges]
        if side>=4:
            for edge in u_edges:
                groups.append(incident(other(origin,edge))-{edge})
            assert sum(map(len,groups)) == 64
        assert len(set.union(*groups)) == sum(map(len,groups))
    # Local SU(2) tensor weights allowed at a degree-three vertex.
    for j,k in product(range(12),repeat=2):
        for h in range(abs(j-k),j+k+1,2):
            assert max(h,j,k)*2 <= h+j+k


def check_word_budget():
    r = 3*15**4+1
    rho = F(3,92)
    eps = (1+rho*rho)*rho**46/(1-rho**48)
    assert r == 151876 and 2*r*eps < F(1,2**208)
    assert (576*128)**2 * 45**3 < (2**26)**2
    assert (576*128**2)**2 * 45**3 < (2**34)**2
    assert 6*45**4*128 < 2**32
    assert 4*(2**34+3*2**26*2**32) < 2**63
    assert 2**34+2*2**26*2**32 < 2**60
    assert 4*(2**26*2**63+2**60*2**28) < 2**94
    value_err, slope_err = F(2**57,2**208), F(2**94,2**208)
    assert value_err < min(F(13942,10**18),F(77816,10**18),F(254476,10**18),
                           F(38960,10**23),F(44827,10**23))
    assert slope_err < F(91,10**15)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_class_fold()
    check_local_edges()
    check_word_budget()
    print('Class multipliers, translated Haar moments and 151876-cycle Ward margins passed.')
