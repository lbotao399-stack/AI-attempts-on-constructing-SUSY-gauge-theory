#!/usr/bin/env python3
"""Exact full-link cubic stationarity and minimized sixth-order certificate.

The two transverse colour derivatives vanish by the constant Cartan stabilizer.
Every Cartan link derivative, every original plaquette, and every ordered path
are checked, with no restriction on the varied link coordinates.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from pathlib import Path
import importlib.util
import json

spec = importlib.util.spec_from_file_location('sixth', Path(__file__).with_name('verify_axis_sixth.py'))
sixth = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sixth)


def check(y, coarse_sizes):
    expected, history, cubic = sixth.response(y, 1)
    f = history[0]
    m = len(y)
    assert coarse_sizes[1] == m
    sizes = tuple(3*v for v in coarse_sizes)
    sites = list(product(*(range(v) for v in sizes)))
    coarse = list(product(*(range(v) for v in coarse_sizes)))
    offsets = list(product(range(3), repeat=4))
    longitudinal_linear = []
    longitudinal_cubic = []
    for x in range(m):
        raw = [s*(f[3*x+r]-f[(3*x+3+r)%(3*m)]) for r,s in product(range(3),repeat=2)]
        raw3 = [s*(cubic[3*x+r]-cubic[(3*x+3+r)%(3*m)]) for r,s in product(range(3),repeat=2)]
        mean = sum(raw)/9
        mean3 = sum(raw3)/9
        centered_third = sum((v-mean)**3 for v in raw)/9
        longitudinal_linear.append(-mean/3)
        longitudinal_cubic.append((-mean3+centered_third/24)/3)

    def shift(x, mu, step=1):
        return tuple((v+(step if k==mu else 0))%sizes[k] for k,v in enumerate(x))

    def angle(x, mu, degree):
        if mu == 2:
            return f[x[1]] if degree == 1 else cubic[x[1]]
        if mu == 1:
            return longitudinal_linear[x[1]//3] if degree == 1 else longitudinal_cubic[x[1]//3]
        return F(0)

    def connector(root, r):
        pos = root
        terms = []
        for mu, count in enumerate(r):
            for _ in range(count):
                terms.append((pos,mu,1))
                pos = shift(pos,mu)
        return pos, terms

    gradient1 = defaultdict(F)
    gradient3 = defaultdict(F)
    sixth_coefficient = F(0)
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1,4):
                terms = [(x,mu,1),(shift(x,mu),nu,1),(shift(x,nu),mu,-1),(x,nu,-1)]
                linear_curl = sum(sign*angle(v,k,1) for v,k,sign in terms)
                cubic_curl = sum(sign*angle(v,k,3) for v,k,sign in terms)
                sixth_coefficient += linear_curl**6/F(11520)-linear_curl**3*cubic_curl/F(24)+cubic_curl*cubic_curl/F(2)
                for v,k,sign in terms:
                    gradient1[v,k] += sign*linear_curl
                    gradient3[v,k] += sign*(cubic_curl-linear_curl**3/F(24))
    longitudinal_raw_sixth = F(0)
    longitudinal_after_lift = F(0)
    path_count = 0
    for coarse_x in coarse:
        root = tuple(3*v for v in coarse_x)
        for mu in range(4):
            target = shift(root,mu,3)
            paths = []
            linear_residuals = []
            cubic_residuals = []
            for r in offsets:
                pos, terms = connector(root,r)
                for _ in range(3):
                    terms.append((pos,mu,1))
                    pos = shift(pos,mu)
                end, reverse = connector(target,r)
                assert pos == end
                terms.extend((v,k,-sign) for v,k,sign in reverse)
                paths.append(terms)
                linear_residuals.append(sum(sign*angle(v,k,1) for v,k,sign in terms)-(y[coarse_x[1]] if mu==2 else F(0)))
                cubic_residuals.append(sum(sign*angle(v,k,3) for v,k,sign in terms))
                path_count += 1
            mean1 = sum(linear_residuals)/81
            mean3 = sum(cubic_residuals)/81
            fourth_derivative = sixth.kernel4_gradient(linear_residuals)
            raw6 = sixth.kernel6(linear_residuals)
            term6 = mean3*mean3/2+sum(a*b for a,b in zip(fourth_derivative,cubic_residuals))+raw6
            if mu == 1:
                assert mean1 == 0
                assert term6 == 0
                longitudinal_raw_sixth += raw6
                longitudinal_after_lift += term6
            sixth_coefficient += term6
            for terms, derivative in zip(paths,fourth_derivative):
                for v,k,sign in terms:
                    gradient1[v,k] += sign*mean1/81
                    gradient3[v,k] += sign*(mean3/81+derivative)
    assert all(v==0 for v in gradient1.values())
    assert all(v==0 for v in gradient3.values())
    transverse = coarse_sizes[0]*coarse_sizes[2]*coarse_sizes[3]
    assert sixth_coefficient/transverse == F(expected['sixth_minimized'])
    return {'coarse_sizes':coarse_sizes, 'profile':list(map(str,y)),
            'cartan_link_coordinates_checked':4*len(sites),
            'plaquettes_checked':6*len(sites), 'ordered_paths_checked':path_count,
            'nonzero_linear_euler_residuals':0, 'nonzero_cubic_euler_residuals':0,
            'longitudinal_sixth_without_phase_correction':str(longitudinal_raw_sixth/transverse),
            'longitudinal_sixth_with_phase_correction':str(longitudinal_after_lift/transverse),
            'sixth_minimized_per_transverse_site':str(sixth_coefficient/transverse)}


if __name__ == '__main__':
    cases = [([F(1),F(-1)],(1,2,1,1)),
             ([F(1),F(-1,2),F(-1,2)],(2,3,2,2)),
             ([F(2),F(-1,3),F(1,7)],(1,3,1,1))]
    print(json.dumps([check(y,sizes) for y,sizes in cases],indent=2,sort_keys=True))
