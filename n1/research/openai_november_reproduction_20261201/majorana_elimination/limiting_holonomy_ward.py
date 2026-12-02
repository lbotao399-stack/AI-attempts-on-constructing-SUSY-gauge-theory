"""Numerical integral for the limiting N^4-scaled first Ward correction."""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod
import argparse
import json

import numpy as np


def modes(spatial, time):
    squared = np.sum(spatial**2, axis=1)
    q = np.sqrt(squared)
    winding = np.exp(-q)
    minus = -np.expm1(-q)
    fd = minus**2 + 4*winding*np.cos(time/2)**2
    gd = minus**2 + 4*winding*np.sin(time/2)**2
    regular = (q>0) | (time!=0)
    gauge = np.where(regular,gd,1)
    log = np.log(fd).sum() - np.log(gauge).sum()
    both = -np.expm1(-2*q)
    # The central neutral spatial mode has its exact separated-clover value.
    norm = np.full(len(q),1.5)
    norm[regular] = (2*q[regular]*(np.exp(-2*q[regular]/3)+np.exp(-4*q[regular]/3))
                    *both[regular]/(both[regular]**2+4*winding[regular]**2*np.sin(time)**2))
    lift = (squared**2 + np.sum(spatial**4,axis=1))/8
    return log, norm.sum(), np.sum(norm*lift)


def integrate(order, cutoff):
    integers = np.indices((2*cutoff+1,)*3).reshape(3,-1).T-cutoff
    lattice = 2*np.pi*integers
    central, norm, lifted = modes(lattice,0)
    beta = lifted/norm
    nodes, weights = np.polynomial.legendre.leggauss(order)
    nodes, weights = (1+nodes)/2, weights/2
    integral = 0.
    for i, radius in enumerate(np.pi*nodes):
        for tri in combinations_with_replacement(range(order),3):
            coordinates = radius*np.array([1,*(nodes[j] for j in tri)])
            price = (32/np.pi**2)*weights[i]*np.pi*radius**3*prod(weights[j] for j in tri)
            price *= factorial(3)//prod(factorial(k) for k in Counter(tri).values())
            for t in range(4):
                log, charged, moment = modes(lattice+np.delete(coordinates,t),coordinates[t])
                integral += price*np.exp(2*(log-central))*(2/3)*(moment-beta*charged)/norm
    return dict(order=order,cutoff=cutoff,central=beta,coefficient=integral)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order',type=int)
    parser.add_argument('cutoff',type=int)
    args=parser.parse_args()
    if args.order<1 or args.cutoff<1:parser.error('positive integers required')
    print(json.dumps(integrate(args.order,args.cutoff)))
