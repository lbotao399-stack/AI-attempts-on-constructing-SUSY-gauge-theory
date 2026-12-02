"""Tensor Gauss quadrature of the complete first logarithmic Ward coefficient.

Build holonomy_ward_rows.cpp with a C++17 compiler. Each optional shard is an
independent partial sum of the exterior coefficient. Add the universal term once.
"""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod
import json
import subprocess

import numpy as np


def mass_and_derivative(central, increment):
    p, pd, pe, q, qd, qe = central
    u, ud, ue, v, vd, ve = increment
    denominator = -(p*qe+q*pe)
    mass = (pd*qe-qd*pe)/denominator
    change = (ud*qe+pd*ve-vd*pe-qd*ue+mass*(u*qe+p*ve+v*pe+q*ue))/denominator
    return mass, change


def integrate(binary, period, mass, order, shard, shards):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    nodes, weights = (1+nodes)/2, weights/2
    angles, prices = [], []
    triplets = list(combinations_with_replacement(range(order), 3))
    for i in range(order):
        radius = np.pi*nodes[i]
        for index, tri in enumerate(triplets):
            if (i*len(triplets)+index)%shards != shard:
                continue
            # The three nonmaximal coordinates span the unit cube.
            repeats = factorial(3)//prod(factorial(k) for k in Counter(tri).values())
            coordinates = radius*np.array([1, *(nodes[j] for j in tri)])
            price = weights[i]*np.pi*radius**3*repeats*prod(weights[j] for j in tri)
            # 16 sign choices, 4 maximal-coordinate sectors, then an average
            # over which of these four entries occupies the physical time axis.
            price *= 16*4 * (2/np.pi**2) / 4
            for time in range(4):
                angles.append([coordinates[time], *np.delete(coordinates,time)])
                prices.append(price)
    text = ''.join(' '.join(map(str,theta))+'\n' for theta in angles)
    result = subprocess.run([binary,str(period),str(mass)],input=text,text=True,
                            stdout=subprocess.PIPE,check=True).stdout.splitlines()
    assert len(result)==2+len(angles)
    compact, harmonic = [np.fromstring(s, sep=' ', dtype=np.longdouble) for s in result[:2]]
    integral = np.zeros(6, dtype=np.longdouble)
    for price, row in zip(prices,result[2:]):
        density, *values=np.fromstring(row,sep=' ',dtype=np.longdouble)
        integral += price*density*(values-compact)
    central, exterior = mass_and_derivative(compact,integral)
    _, universal = mass_and_derivative(compact,-harmonic/3)
    return dict(period=period,mass=mass,order=order,shard=shard,shards=shards,
                angles=len(angles),central=float(central),exterior=float(exterior),
                universal=float(universal))


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('binary')
    p.add_argument('order',type=int)
    p.add_argument('--period',type=int,default=36)
    p.add_argument('--mass',type=float,default=-1/2592)
    p.add_argument('--shard',type=int,default=0)
    p.add_argument('--shards',type=int,default=1)
    a=p.parse_args()
    if not (a.order>=1 and 0<=a.shard<a.shards):
        p.error('invalid order or shard')
    print(json.dumps(integrate(a.binary,a.period,a.mass,a.order,a.shard,a.shards)))
